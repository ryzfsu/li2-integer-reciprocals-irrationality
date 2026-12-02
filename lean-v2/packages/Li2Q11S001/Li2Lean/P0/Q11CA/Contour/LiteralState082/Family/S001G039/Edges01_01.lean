/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G039.Coordinates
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
def q11EdgeS001G039082P01U : Rat := ((5073606086924607494407 : Rat) / 2509318189404783902500)
def q11EdgeS001G039082P01LogArgument : Rat := ((25863642517922495976174656340717590536281649 : Rat) / 6296677775677702939479155152723129506250000)
def q11EdgeS001G039082P01AtanArgument : Rat := ((5073606086924607494407 : Rat) / 349519373775000000000)
theorem q11EdgeS001G039082P01U_exact : q11EdgeS001G039082X - pinnedEdge 1 = q11EdgeS001G039082P01U := by
  have hBridge1 : q11EdgeS001G039082X = N3.frac (12029200815902802915689) (5018636378809567805000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2509318189404783902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029200815902802915689 : Int) * 32 - (12 : Int) * 5018636378809567805000) * (2509318189404783902500 : Int) = (5073606086924607494407 : Int) * 5018636378809567805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G039082X - pinnedEdge 1) = N3.frac (5073606086924607494407) (2509318189404783902500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G039082P01U = N3.frac (5073606086924607494407) (2509318189404783902500) := rfl
  have hInt9 : (2509318189404783902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2509318189404783902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5073606086924607494407 : Int) * 2509318189404783902500 = (5073606086924607494407 : Int) * 2509318189404783902500 := rfl
  have hBridge12 : (q11EdgeS001G039082X - pinnedEdge 1) = q11EdgeS001G039082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G039082P01LogArgument_exact : q11EdgeS001G039082P01U ^ 2 + q11EdgeS001G039082Y ^ 2 = q11EdgeS001G039082P01LogArgument := by
  have hBridge1 : q11EdgeS001G039082P01U = N3.frac (5073606086924607494407) (2509318189404783902500) := rfl
  have hInt2 : (2509318189404783902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2509318189404783902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6296677775677702939479155152723129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5073606086924607494407 : Int) * (5073606086924607494407 : Int) * (6296677775677702939479155152723129506250000 : Int) = (25741478725278427818424031340717590536281649 : Int) * 2509318189404783902500 * 2509318189404783902500 := rfl
  have hBridge6 : (q11EdgeS001G039082P01U * q11EdgeS001G039082P01U) = N3.frac (25741478725278427818424031340717590536281649) (6296677775677702939479155152723129506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P01U ^ 2) = (q11EdgeS001G039082P01U * q11EdgeS001G039082P01U) := pow_two q11EdgeS001G039082P01U
  have hBridge8 : (q11EdgeS001G039082P01U ^ 2) = N3.frac (25741478725278427818424031340717590536281649) (6296677775677702939479155152723129506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt10 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1007468444108432470316664824435700721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139807749510000000 : Int) * (139807749510000000 : Int) * (1007468444108432470316664824435700721 : Int) = (19546206823050905240100000000000000 : Int) * 1003727275761913561 * 1003727275761913561 := rfl
  have hBridge14 : (q11EdgeS001G039082Y * q11EdgeS001G039082Y) = N3.frac (19546206823050905240100000000000000) (1007468444108432470316664824435700721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G039082Y ^ 2) = (q11EdgeS001G039082Y * q11EdgeS001G039082Y) := pow_two q11EdgeS001G039082Y
  have hBridge16 : (q11EdgeS001G039082Y ^ 2) = N3.frac (19546206823050905240100000000000000) (1007468444108432470316664824435700721) := hBridge15.trans hBridge14
  have hInt17 : (6296677775677702939479155152723129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1007468444108432470316664824435700721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6296677775677702939479155152723129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25741478725278427818424031340717590536281649 : Int) * 1007468444108432470316664824435700721 + (19546206823050905240100000000000000 : Int) * 6296677775677702939479155152723129506250000) * (6296677775677702939479155152723129506250000 : Int) = (25863642517922495976174656340717590536281649 : Int) * 6296677775677702939479155152723129506250000 * 1007468444108432470316664824435700721 := rfl
  have hBridge21 : ((q11EdgeS001G039082P01U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = N3.frac (25863642517922495976174656340717590536281649) (6296677775677702939479155152723129506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G039082P01LogArgument = N3.frac (25863642517922495976174656340717590536281649) (6296677775677702939479155152723129506250000) := rfl
  have hInt23 : (6296677775677702939479155152723129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6296677775677702939479155152723129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25863642517922495976174656340717590536281649 : Int) * 6296677775677702939479155152723129506250000 = (25863642517922495976174656340717590536281649 : Int) * 6296677775677702939479155152723129506250000 := rfl
  have hBridge26 : ((q11EdgeS001G039082P01U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = q11EdgeS001G039082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G039082P01AtanArgument_exact : q11EdgeS001G039082P01U / q11EdgeS001G039082Y = q11EdgeS001G039082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G039082P01U = N3.frac (5073606086924607494407) (2509318189404783902500) := rfl
  have hBridge2 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt3 : (2509318189404783902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (349519373775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (139807749510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5073606086924607494407 : Int) * 1003727275761913561 * (349519373775000000000 : Int) = (5073606086924607494407 : Int) * 2509318189404783902500 * (139807749510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G039082P01U / q11EdgeS001G039082Y) = N3.frac (5073606086924607494407) (349519373775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G039082P01AtanArgument = N3.frac (5073606086924607494407) (349519373775000000000) := rfl
  have hInt10 : (349519373775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (349519373775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5073606086924607494407 : Int) * 349519373775000000000 = (5073606086924607494407 : Int) * 349519373775000000000 := rfl
  have hBridge13 : (q11EdgeS001G039082P01U / q11EdgeS001G039082Y) = q11EdgeS001G039082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G039082P01LogK : Int := 2
def q11EdgeS001G039082P01LogDown : Rat := ((1129062685839 : Rat) / 1099511627776)
def q11EdgeS001G039082P01LogUp : Rat := ((70566417865 : Rat) / 68719476736)
def q11EdgeS001G039082P01LogY : Rat := ((29551058063 : Rat) / 2228574313615)
theorem q11EdgeS001G039082P01LogK_exact : logRed q11EdgeS001G039082P01LogArgument = q11EdgeS001G039082P01LogK := by
  have hBridge1 : q11EdgeS001G039082P01LogArgument = N3.frac (25863642517922495976174656340717590536281649) (6296677775677702939479155152723129506250000) := rfl
  have hInt2 : (6296677775677702939479155152723129506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1099710124065309589516966718696416557370849 : Int) * 25863642517922495976174656340717590536281649 + (-4517066068082884421768953830935188669811601 : Int) * 6296677775677702939479155152723129506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G039082P01LogArgument.num = (25863642517922495976174656340717590536281649 : Int) ∧ q11EdgeS001G039082P01LogArgument.den = (6296677775677702939479155152723129506250000 : Nat) := N3.canonical hInt2 (1099710124065309589516966718696416557370849) (-4517066068082884421768953830935188669811601) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25863642517922495976174656340717590536281649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25863642517922495976174656340717590536281649 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25863642517922495976174656340717590536281649 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6296677775677702939479155152723129506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6296677775677702939479155152723129506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6296677775677702939479155152723129506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6296677775677702939479155152723129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25863642517922495976174656340717590536281649 : Int) * 1 * (25186711102710811757916620610892518025000000 : Int) = (25863642517922495976174656340717590536281649 : Int) * 6296677775677702939479155152723129506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G039082P01LogArgument / pow2z (2 : Int)) = N3.frac (25863642517922495976174656340717590536281649) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25186711102710811757916620610892518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25186711102710811757916620610892518024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25863642517922495976174656340717590536281649 : Int) * 3 ≤ (4 : Int) * 25186711102710811757916620610892518025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23155916857075759103142513421417300491155053 rfl
  have hBridge42 : (q11EdgeS001G039082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25186711102710811757916620610892518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25186711102710811757916620610892518024999999 rfl
  have hInt45 : (2 : Int) * 25186711102710811757916620610892518025000000 ≤ (25863642517922495976174656340717590536281649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27217505348345864412690727800367735558844947 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G039082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G039082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G039082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25863642517922495976174656340717590536281649 : Int) - (Nat.log2 6296677775677702939479155152723129506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G039082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G039082P01LogDown_exact : rdn (q11EdgeS001G039082P01LogArgument / pow2z q11EdgeS001G039082P01LogK) = q11EdgeS001G039082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G039082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G039082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P01LogArgument = N3.frac (25863642517922495976174656340717590536281649) (6296677775677702939479155152723129506250000) := rfl
  have hInt10 : (6296677775677702939479155152723129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25863642517922495976174656340717590536281649 : Int) * 1 * (25186711102710811757916620610892518025000000 : Int) = (25863642517922495976174656340717590536281649 : Int) * 6296677775677702939479155152723129506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P01LogArgument / pow2z q11EdgeS001G039082P01LogK) = N3.frac (25863642517922495976174656340717590536281649) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25186711102710811757916620610892518025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1129062685839 : Int) * 25186711102710811757916620610892518025000000 ≤ (25863642517922495976174656340717590536281649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19896287475325768907106298207468930412482624 rfl
  have hInt18 : (25863642517922495976174656340717590536281649 : Int) * 1099511627776 < ((1129062685839 : Int)+1) * 25186711102710811757916620610892518025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5290423627385042850810322403423587612517375 rfl
  have hBridge19 : (rdn (q11EdgeS001G039082P01LogArgument / pow2z q11EdgeS001G039082P01LogK)) = N3.frac (1129062685839) 1099511627776 := root129_rdn_cert (1129062685839 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082P01LogDown = N3.frac (1129062685839) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1129062685839 : Int) * 1099511627776 = (1129062685839 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G039082P01LogArgument / pow2z q11EdgeS001G039082P01LogK)) = q11EdgeS001G039082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082P01LogUp_exact : rup (q11EdgeS001G039082P01LogArgument / pow2z q11EdgeS001G039082P01LogK) = q11EdgeS001G039082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G039082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G039082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P01LogArgument = N3.frac (25863642517922495976174656340717590536281649) (6296677775677702939479155152723129506250000) := rfl
  have hInt10 : (6296677775677702939479155152723129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25863642517922495976174656340717590536281649 : Int) * 1 * (25186711102710811757916620610892518025000000 : Int) = (25863642517922495976174656340717590536281649 : Int) * 6296677775677702939479155152723129506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P01LogArgument / pow2z q11EdgeS001G039082P01LogK) = N3.frac (25863642517922495976174656340717590536281649) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25186711102710811757916620610892518025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1129062685840 : Int)-1) * 25186711102710811757916620610892518025000000 < (25863642517922495976174656340717590536281649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19896287475325768907106298207468930412482623 rfl
  have hInt18 : (25863642517922495976174656340717590536281649 : Int) * 1099511627776 ≤ (1129062685840 : Int) * 25186711102710811757916620610892518025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5290423627385042850810322403423587612517376 rfl
  have hBridge19 : (rup (q11EdgeS001G039082P01LogArgument / pow2z q11EdgeS001G039082P01LogK)) = N3.frac (1129062685840) 1099511627776 := root129_rup_cert (1129062685840 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082P01LogUp = N3.frac (70566417865) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1129062685840 : Int) * 68719476736 = (70566417865 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G039082P01LogArgument / pow2z q11EdgeS001G039082P01LogK)) = q11EdgeS001G039082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082P01LogY_exact : logCoordinate q11EdgeS001G039082P01LogDown = q11EdgeS001G039082P01LogY := by
  have hBridge1 : q11EdgeS001G039082P01LogDown = N3.frac (1129062685839) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1129062685839 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (29551058063 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G039082P01LogDown - (1 : Rat)) = N3.frac (29551058063) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1129062685839 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2228574313615 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G039082P01LogDown + (1 : Rat)) = N3.frac (2228574313615) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29551058063 : Int) * 1099511627776 * (2228574313615 : Int) = (29551058063 : Int) * 1099511627776 * (2228574313615 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G039082P01LogDown - (1 : Rat)) / (q11EdgeS001G039082P01LogDown + (1 : Rat))) = N3.frac (29551058063) (2228574313615) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G039082P01LogDown = ((q11EdgeS001G039082P01LogDown - (1 : Rat)) / (q11EdgeS001G039082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G039082P01LogDown = N3.frac (29551058063) (2228574313615) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G039082P01LogY = N3.frac (29551058063) (2228574313615) := rfl
  have hInt23 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29551058063 : Int) * 2228574313615 = (29551058063 : Int) * 2228574313615 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G039082P01LogDown = q11EdgeS001G039082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G039082P01LogH0 : Rat := ((2094256616137716188157008454254568722767619170957415254505709179045072435533655741450232657777504899987583819370292995530210812 : Rat) / 2094133866325820291800969419170171748521668383720070739580531216062580770001768951048016852734384079318040099318977556220703125)
def q11EdgeS001G039082P01LogH1 : Rat := ((140564212819118191692195753882336545819535128005337720572969836977646083231972765827261139399479479623 : Rat) / 421648149950805011329998115476619266214593788002432777900125372579476339237063730377451130302083203125)
def q11EdgeS001G039082P01LogH2 : Rat := ((16981674095330249143084325544841096852420582699056707843433339048031385088992 : Rat) / 84897706500905779522457451717725209254709414559387194879032905986743513703125)
def q11EdgeS001G039082P01LogH3 : Rat := ((2442322856600217132766324110698008514027014092247343 : Rat) / 17093921958284116164548829983325094505831347527883125)
def q11EdgeS001G039082P01LogH4 : Rat := ((54639837569644037293858196 : Rat) / 491687803659152269062454275)
def q11EdgeS001G039082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082P01LogP1 : Rat := ((873265032642797311969 : Rat) / 4966543471304568374368225)
def q11EdgeS001G039082P01LogP2 : Rat := ((762591817236625854825433920290571910656961 : Rat) / 24666554052358031983475945141883253255167889650625)
def q11EdgeS001G039082P01LogP3 : Rat := ((665944768172272198935417927913587480554965620271742955658466209 : Rat) / 122507512988320028170934273762951239905785590994786716997161480500351390625)
def q11EdgeS001G039082P01LogP4 : Rat := ((581546279716259370217003537347508131934097275157766417934750222297076925562617755521 : Rat) / 608438888817900449249636530269291870439529275616786115295996208628392985912068875003536984562890625)
def q11EdgeS001G039082P01LogP5 : Rat := ((507844030939716575240035152184983573978432406329366033534294640628699270235887268596479637911930809130849 : Rat) / 3021838190946349627418426290288848121964889442597504674719381264159568210680763277125565444061160287616219479536764150390625)
def q11EdgeS001G039082P01LogP6 : Rat := ((443482434256021363135471188500953687427327421022805837782915750869785676113489490263797650900037289803468292236192938394831681 : Rat) / 15008090738583400398758615272248384848683609835950877285451731524908576815695385651768827212156140269992673890788399145406541641717764100371337890625)
theorem q11EdgeS001G039082P01LogH6_exact : hsum (q11EdgeS001G039082P01LogY ^ 2) 6 0 = q11EdgeS001G039082P01LogH6 := by
  have hBridge1 : q11EdgeS001G039082P01LogY = N3.frac (29551058063) (2228574313615) := rfl
  have hInt2 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29551058063 : Int) * (29551058063 : Int) * (4966543471304568374368225 : Int) = (873265032642797311969 : Int) * 2228574313615 * 2228574313615 := rfl
  have hBridge6 : (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) = N3.frac (873265032642797311969) (4966543471304568374368225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P01LogY ^ 2) = (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) := pow_two q11EdgeS001G039082P01LogY
  have hBridge8 : (q11EdgeS001G039082P01LogY ^ 2) = N3.frac (873265032642797311969) (4966543471304568374368225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G039082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G039082P01LogH5_exact : hsum (q11EdgeS001G039082P01LogY ^ 2) 5 1 = q11EdgeS001G039082P01LogH5 := by
  have hBridge1 : q11EdgeS001G039082P01LogY = N3.frac (29551058063) (2228574313615) := rfl
  have hInt2 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29551058063 : Int) * (29551058063 : Int) * (4966543471304568374368225 : Int) = (873265032642797311969 : Int) * 2228574313615 * 2228574313615 := rfl
  have hBridge6 : (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) = N3.frac (873265032642797311969) (4966543471304568374368225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P01LogY ^ 2) = (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) := pow_two q11EdgeS001G039082P01LogY
  have hBridge8 : (q11EdgeS001G039082P01LogY ^ 2) = N3.frac (873265032642797311969) (4966543471304568374368225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (873265032642797311969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4966543471304568374368225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G039082P01LogY ^ 2) * q11EdgeS001G039082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082P01LogY ^ 2) * q11EdgeS001G039082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082P01LogY ^ 2) * q11EdgeS001G039082P01LogH6)) = q11EdgeS001G039082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P01LogY ^ 2) 5 0 q11EdgeS001G039082P01LogH6 q11EdgeS001G039082P01LogH5 q11EdgeS001G039082P01LogH6_exact hBridge32
theorem q11EdgeS001G039082P01LogH4_exact : hsum (q11EdgeS001G039082P01LogY ^ 2) 4 2 = q11EdgeS001G039082P01LogH4 := by
  have hBridge1 : q11EdgeS001G039082P01LogY = N3.frac (29551058063) (2228574313615) := rfl
  have hInt2 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29551058063 : Int) * (29551058063 : Int) * (4966543471304568374368225 : Int) = (873265032642797311969 : Int) * 2228574313615 * 2228574313615 := rfl
  have hBridge6 : (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) = N3.frac (873265032642797311969) (4966543471304568374368225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P01LogY ^ 2) = (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) := pow_two q11EdgeS001G039082P01LogY
  have hBridge8 : (q11EdgeS001G039082P01LogY ^ 2) = N3.frac (873265032642797311969) (4966543471304568374368225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P01LogH4 = N3.frac (54639837569644037293858196) (491687803659152269062454275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54631978184350252118050475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (873265032642797311969 : Int) * (1 : Int) * (54631978184350252118050475 : Int) = (873265032642797311969 : Int) * 4966543471304568374368225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G039082P01LogY ^ 2) * q11EdgeS001G039082P01LogH5) = N3.frac (873265032642797311969) (54631978184350252118050475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54631978184350252118050475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (491687803659152269062454275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54631978184350252118050475 + (873265032642797311969 : Int) * 9) * (491687803659152269062454275 : Int) = (54639837569644037293858196 : Int) * 9 * 54631978184350252118050475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082P01LogY ^ 2) * q11EdgeS001G039082P01LogH5)) = N3.frac (54639837569644037293858196) (491687803659152269062454275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (491687803659152269062454275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (491687803659152269062454275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54639837569644037293858196 : Int) * 491687803659152269062454275 = (54639837569644037293858196 : Int) * 491687803659152269062454275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082P01LogY ^ 2) * q11EdgeS001G039082P01LogH5)) = q11EdgeS001G039082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P01LogY ^ 2) 4 1 q11EdgeS001G039082P01LogH5 q11EdgeS001G039082P01LogH4 q11EdgeS001G039082P01LogH5_exact hBridge32
theorem q11EdgeS001G039082P01LogH3_exact : hsum (q11EdgeS001G039082P01LogY ^ 2) 3 3 = q11EdgeS001G039082P01LogH3 := by
  have hBridge1 : q11EdgeS001G039082P01LogY = N3.frac (29551058063) (2228574313615) := rfl
  have hInt2 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29551058063 : Int) * (29551058063 : Int) * (4966543471304568374368225 : Int) = (873265032642797311969 : Int) * 2228574313615 * 2228574313615 := rfl
  have hBridge6 : (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) = N3.frac (873265032642797311969) (4966543471304568374368225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P01LogY ^ 2) = (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) := pow_two q11EdgeS001G039082P01LogY
  have hBridge8 : (q11EdgeS001G039082P01LogY ^ 2) = N3.frac (873265032642797311969) (4966543471304568374368225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P01LogH3 = N3.frac (2442322856600217132766324110698008514027014092247343) (17093921958284116164548829983325094505831347527883125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P01LogH4 = N3.frac (54639837569644037293858196) (491687803659152269062454275) := rfl
  have hInt19 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (491687803659152269062454275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2441988851183445166364118569046442072261621075411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (873265032642797311969 : Int) * (54639837569644037293858196 : Int) * (2441988851183445166364118569046442072261621075411875 : Int) = (47715059538852343172220235938063109341859547924 : Int) * 4966543471304568374368225 * 491687803659152269062454275 := rfl
  have hBridge23 : ((q11EdgeS001G039082P01LogY ^ 2) * q11EdgeS001G039082P01LogH4) = N3.frac (47715059538852343172220235938063109341859547924) (2441988851183445166364118569046442072261621075411875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2441988851183445166364118569046442072261621075411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17093921958284116164548829983325094505831347527883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2441988851183445166364118569046442072261621075411875 + (47715059538852343172220235938063109341859547924 : Int) * 7) * (17093921958284116164548829983325094505831347527883125 : Int) = (2442322856600217132766324110698008514027014092247343 : Int) * 7 * 2441988851183445166364118569046442072261621075411875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082P01LogY ^ 2) * q11EdgeS001G039082P01LogH4)) = N3.frac (2442322856600217132766324110698008514027014092247343) (17093921958284116164548829983325094505831347527883125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17093921958284116164548829983325094505831347527883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17093921958284116164548829983325094505831347527883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2442322856600217132766324110698008514027014092247343 : Int) * 17093921958284116164548829983325094505831347527883125 = (2442322856600217132766324110698008514027014092247343 : Int) * 17093921958284116164548829983325094505831347527883125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082P01LogY ^ 2) * q11EdgeS001G039082P01LogH4)) = q11EdgeS001G039082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P01LogY ^ 2) 3 2 q11EdgeS001G039082P01LogH4 q11EdgeS001G039082P01LogH3 q11EdgeS001G039082P01LogH4_exact hBridge32
theorem q11EdgeS001G039082P01LogH2_exact : hsum (q11EdgeS001G039082P01LogY ^ 2) 2 4 = q11EdgeS001G039082P01LogH2 := by
  have hBridge1 : q11EdgeS001G039082P01LogY = N3.frac (29551058063) (2228574313615) := rfl
  have hInt2 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29551058063 : Int) * (29551058063 : Int) * (4966543471304568374368225 : Int) = (873265032642797311969 : Int) * 2228574313615 * 2228574313615 := rfl
  have hBridge6 : (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) = N3.frac (873265032642797311969) (4966543471304568374368225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P01LogY ^ 2) = (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) := pow_two q11EdgeS001G039082P01LogY
  have hBridge8 : (q11EdgeS001G039082P01LogY ^ 2) = N3.frac (873265032642797311969) (4966543471304568374368225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P01LogH2 = N3.frac (16981674095330249143084325544841096852420582699056707843433339048031385088992) (84897706500905779522457451717725209254709414559387194879032905986743513703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P01LogH3 = N3.frac (2442322856600217132766324110698008514027014092247343) (17093921958284116164548829983325094505831347527883125) := rfl
  have hInt19 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17093921958284116164548829983325094505831347527883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84897706500905779522457451717725209254709414559387194879032905986743513703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (873265032642797311969 : Int) * (2442322856600217132766324110698008514027014092247343 : Int) * (84897706500905779522457451717725209254709414559387194879032905986743513703125 : Int) = (2132795149093238592835201296055001478699787179268867626757850682682348367 : Int) * 4966543471304568374368225 * 17093921958284116164548829983325094505831347527883125 := rfl
  have hBridge23 : ((q11EdgeS001G039082P01LogY ^ 2) * q11EdgeS001G039082P01LogH3) = N3.frac (2132795149093238592835201296055001478699787179268867626757850682682348367) (84897706500905779522457451717725209254709414559387194879032905986743513703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84897706500905779522457451717725209254709414559387194879032905986743513703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84897706500905779522457451717725209254709414559387194879032905986743513703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84897706500905779522457451717725209254709414559387194879032905986743513703125 + (2132795149093238592835201296055001478699787179268867626757850682682348367 : Int) * 5) * (84897706500905779522457451717725209254709414559387194879032905986743513703125 : Int) = (16981674095330249143084325544841096852420582699056707843433339048031385088992 : Int) * 5 * 84897706500905779522457451717725209254709414559387194879032905986743513703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082P01LogY ^ 2) * q11EdgeS001G039082P01LogH3)) = N3.frac (16981674095330249143084325544841096852420582699056707843433339048031385088992) (84897706500905779522457451717725209254709414559387194879032905986743513703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84897706500905779522457451717725209254709414559387194879032905986743513703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84897706500905779522457451717725209254709414559387194879032905986743513703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16981674095330249143084325544841096852420582699056707843433339048031385088992 : Int) * 84897706500905779522457451717725209254709414559387194879032905986743513703125 = (16981674095330249143084325544841096852420582699056707843433339048031385088992 : Int) * 84897706500905779522457451717725209254709414559387194879032905986743513703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082P01LogY ^ 2) * q11EdgeS001G039082P01LogH3)) = q11EdgeS001G039082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P01LogY ^ 2) 2 3 q11EdgeS001G039082P01LogH3 q11EdgeS001G039082P01LogH2 q11EdgeS001G039082P01LogH3_exact hBridge32
theorem q11EdgeS001G039082P01LogH1_exact : hsum (q11EdgeS001G039082P01LogY ^ 2) 1 5 = q11EdgeS001G039082P01LogH1 := by
  have hBridge1 : q11EdgeS001G039082P01LogY = N3.frac (29551058063) (2228574313615) := rfl
  have hInt2 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29551058063 : Int) * (29551058063 : Int) * (4966543471304568374368225 : Int) = (873265032642797311969 : Int) * 2228574313615 * 2228574313615 := rfl
  have hBridge6 : (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) = N3.frac (873265032642797311969) (4966543471304568374368225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P01LogY ^ 2) = (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) := pow_two q11EdgeS001G039082P01LogY
  have hBridge8 : (q11EdgeS001G039082P01LogY ^ 2) = N3.frac (873265032642797311969) (4966543471304568374368225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P01LogH1 = N3.frac (140564212819118191692195753882336545819535128005337720572969836977646083231972765827261139399479479623) (421648149950805011329998115476619266214593788002432777900125372579476339237063730377451130302083203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P01LogH2 = N3.frac (16981674095330249143084325544841096852420582699056707843433339048031385088992) (84897706500905779522457451717725209254709414559387194879032905986743513703125) := rfl
  have hInt19 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84897706500905779522457451717725209254709414559387194879032905986743513703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (421648149950805011329998115476619266214593788002432777900125372579476339237063730377451130302083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (873265032642797311969 : Int) * (16981674095330249143084325544841096852420582699056707843433339048031385088992 : Int) * (421648149950805011329998115476619266214593788002432777900125372579476339237063730377451130302083203125 : Int) = (14829502183187915529715390130123748003865337860127939594712784487303486284855701444095965451745248 : Int) * 4966543471304568374368225 * 84897706500905779522457451717725209254709414559387194879032905986743513703125 := rfl
  have hBridge23 : ((q11EdgeS001G039082P01LogY ^ 2) * q11EdgeS001G039082P01LogH2) = N3.frac (14829502183187915529715390130123748003865337860127939594712784487303486284855701444095965451745248) (421648149950805011329998115476619266214593788002432777900125372579476339237063730377451130302083203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (421648149950805011329998115476619266214593788002432777900125372579476339237063730377451130302083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (421648149950805011329998115476619266214593788002432777900125372579476339237063730377451130302083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 421648149950805011329998115476619266214593788002432777900125372579476339237063730377451130302083203125 + (14829502183187915529715390130123748003865337860127939594712784487303486284855701444095965451745248 : Int) * 3) * (421648149950805011329998115476619266214593788002432777900125372579476339237063730377451130302083203125 : Int) = (140564212819118191692195753882336545819535128005337720572969836977646083231972765827261139399479479623 : Int) * 3 * 421648149950805011329998115476619266214593788002432777900125372579476339237063730377451130302083203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082P01LogY ^ 2) * q11EdgeS001G039082P01LogH2)) = N3.frac (140564212819118191692195753882336545819535128005337720572969836977646083231972765827261139399479479623) (421648149950805011329998115476619266214593788002432777900125372579476339237063730377451130302083203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (421648149950805011329998115476619266214593788002432777900125372579476339237063730377451130302083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (421648149950805011329998115476619266214593788002432777900125372579476339237063730377451130302083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140564212819118191692195753882336545819535128005337720572969836977646083231972765827261139399479479623 : Int) * 421648149950805011329998115476619266214593788002432777900125372579476339237063730377451130302083203125 = (140564212819118191692195753882336545819535128005337720572969836977646083231972765827261139399479479623 : Int) * 421648149950805011329998115476619266214593788002432777900125372579476339237063730377451130302083203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082P01LogY ^ 2) * q11EdgeS001G039082P01LogH2)) = q11EdgeS001G039082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P01LogY ^ 2) 1 4 q11EdgeS001G039082P01LogH2 q11EdgeS001G039082P01LogH1 q11EdgeS001G039082P01LogH2_exact hBridge32
theorem q11EdgeS001G039082P01LogH0_exact : hsum (q11EdgeS001G039082P01LogY ^ 2) 0 6 = q11EdgeS001G039082P01LogH0 := by
  have hBridge1 : q11EdgeS001G039082P01LogY = N3.frac (29551058063) (2228574313615) := rfl
  have hInt2 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29551058063 : Int) * (29551058063 : Int) * (4966543471304568374368225 : Int) = (873265032642797311969 : Int) * 2228574313615 * 2228574313615 := rfl
  have hBridge6 : (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) = N3.frac (873265032642797311969) (4966543471304568374368225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P01LogY ^ 2) = (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) := pow_two q11EdgeS001G039082P01LogY
  have hBridge8 : (q11EdgeS001G039082P01LogY ^ 2) = N3.frac (873265032642797311969) (4966543471304568374368225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P01LogH0 = N3.frac (2094256616137716188157008454254568722767619170957415254505709179045072435533655741450232657777504899987583819370292995530210812) (2094133866325820291800969419170171748521668383720070739580531216062580770001768951048016852734384079318040099318977556220703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P01LogH1 = N3.frac (140564212819118191692195753882336545819535128005337720572969836977646083231972765827261139399479479623) (421648149950805011329998115476619266214593788002432777900125372579476339237063730377451130302083203125) := rfl
  have hInt19 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (421648149950805011329998115476619266214593788002432777900125372579476339237063730377451130302083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2094133866325820291800969419170171748521668383720070739580531216062580770001768951048016852734384079318040099318977556220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (873265032642797311969 : Int) * (140564212819118191692195753882336545819535128005337720572969836977646083231972765827261139399479479623 : Int) * (2094133866325820291800969419170171748521668383720070739580531216062580770001768951048016852734384079318040099318977556220703125 : Int) = (122749811895896356039035084396974245950787237344514925177962982491665531886790402215805043120820669543720051315439309507687 : Int) * 4966543471304568374368225 * 421648149950805011329998115476619266214593788002432777900125372579476339237063730377451130302083203125 := rfl
  have hBridge23 : ((q11EdgeS001G039082P01LogY ^ 2) * q11EdgeS001G039082P01LogH1) = N3.frac (122749811895896356039035084396974245950787237344514925177962982491665531886790402215805043120820669543720051315439309507687) (2094133866325820291800969419170171748521668383720070739580531216062580770001768951048016852734384079318040099318977556220703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2094133866325820291800969419170171748521668383720070739580531216062580770001768951048016852734384079318040099318977556220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2094133866325820291800969419170171748521668383720070739580531216062580770001768951048016852734384079318040099318977556220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2094133866325820291800969419170171748521668383720070739580531216062580770001768951048016852734384079318040099318977556220703125 + (122749811895896356039035084396974245950787237344514925177962982491665531886790402215805043120820669543720051315439309507687 : Int) * 1) * (2094133866325820291800969419170171748521668383720070739580531216062580770001768951048016852734384079318040099318977556220703125 : Int) = (2094256616137716188157008454254568722767619170957415254505709179045072435533655741450232657777504899987583819370292995530210812 : Int) * 1 * 2094133866325820291800969419170171748521668383720070739580531216062580770001768951048016852734384079318040099318977556220703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082P01LogY ^ 2) * q11EdgeS001G039082P01LogH1)) = N3.frac (2094256616137716188157008454254568722767619170957415254505709179045072435533655741450232657777504899987583819370292995530210812) (2094133866325820291800969419170171748521668383720070739580531216062580770001768951048016852734384079318040099318977556220703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2094133866325820291800969419170171748521668383720070739580531216062580770001768951048016852734384079318040099318977556220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2094133866325820291800969419170171748521668383720070739580531216062580770001768951048016852734384079318040099318977556220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2094256616137716188157008454254568722767619170957415254505709179045072435533655741450232657777504899987583819370292995530210812 : Int) * 2094133866325820291800969419170171748521668383720070739580531216062580770001768951048016852734384079318040099318977556220703125 = (2094256616137716188157008454254568722767619170957415254505709179045072435533655741450232657777504899987583819370292995530210812 : Int) * 2094133866325820291800969419170171748521668383720070739580531216062580770001768951048016852734384079318040099318977556220703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082P01LogY ^ 2) * q11EdgeS001G039082P01LogH1)) = q11EdgeS001G039082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P01LogY ^ 2) 0 5 q11EdgeS001G039082P01LogH1 q11EdgeS001G039082P01LogH0 q11EdgeS001G039082P01LogH1_exact hBridge32
theorem q11EdgeS001G039082P01LogP0_exact : (q11EdgeS001G039082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G039082P01LogP0 := by
  have hBridge1 : q11EdgeS001G039082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G039082P01LogP1_exact : (q11EdgeS001G039082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G039082P01LogP1 := by
  have hBridge1 : q11EdgeS001G039082P01LogP1 = N3.frac (873265032642797311969) (4966543471304568374368225) := rfl
  have hBridge2 : q11EdgeS001G039082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082P01LogY = N3.frac (29551058063) (2228574313615) := rfl
  have hInt4 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29551058063 : Int) * (29551058063 : Int) * (4966543471304568374368225 : Int) = (873265032642797311969 : Int) * 2228574313615 * 2228574313615 := rfl
  have hBridge8 : (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) = N3.frac (873265032642797311969) (4966543471304568374368225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P01LogY ^ 2) = (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) := pow_two q11EdgeS001G039082P01LogY
  have hBridge10 : (q11EdgeS001G039082P01LogY ^ 2) = N3.frac (873265032642797311969) (4966543471304568374368225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (873265032642797311969 : Int) * (4966543471304568374368225 : Int) = (873265032642797311969 : Int) * 1 * 4966543471304568374368225 := rfl
  have hBridge15 : (q11EdgeS001G039082P01LogP0 * (q11EdgeS001G039082P01LogY ^ 2)) = N3.frac (873265032642797311969) (4966543471304568374368225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (873265032642797311969 : Int) * 4966543471304568374368225 = (873265032642797311969 : Int) * 4966543471304568374368225 := rfl
  have hBridge19 : (q11EdgeS001G039082P01LogP0 * (q11EdgeS001G039082P01LogY ^ 2)) = q11EdgeS001G039082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P01LogY ^ 2) 0 q11EdgeS001G039082P01LogP0 q11EdgeS001G039082P01LogP1 q11EdgeS001G039082P01LogP0_exact hBridge19
theorem q11EdgeS001G039082P01LogP2_exact : (q11EdgeS001G039082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G039082P01LogP2 := by
  have hBridge1 : q11EdgeS001G039082P01LogP2 = N3.frac (762591817236625854825433920290571910656961) (24666554052358031983475945141883253255167889650625) := rfl
  have hBridge2 : q11EdgeS001G039082P01LogP1 = N3.frac (873265032642797311969) (4966543471304568374368225) := rfl
  have hBridge3 : q11EdgeS001G039082P01LogY = N3.frac (29551058063) (2228574313615) := rfl
  have hInt4 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29551058063 : Int) * (29551058063 : Int) * (4966543471304568374368225 : Int) = (873265032642797311969 : Int) * 2228574313615 * 2228574313615 := rfl
  have hBridge8 : (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) = N3.frac (873265032642797311969) (4966543471304568374368225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P01LogY ^ 2) = (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) := pow_two q11EdgeS001G039082P01LogY
  have hBridge10 : (q11EdgeS001G039082P01LogY ^ 2) = N3.frac (873265032642797311969) (4966543471304568374368225) := hBridge9.trans hBridge8
  have hInt11 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24666554052358031983475945141883253255167889650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (873265032642797311969 : Int) * (873265032642797311969 : Int) * (24666554052358031983475945141883253255167889650625 : Int) = (762591817236625854825433920290571910656961 : Int) * 4966543471304568374368225 * 4966543471304568374368225 := rfl
  have hBridge15 : (q11EdgeS001G039082P01LogP1 * (q11EdgeS001G039082P01LogY ^ 2)) = N3.frac (762591817236625854825433920290571910656961) (24666554052358031983475945141883253255167889650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24666554052358031983475945141883253255167889650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24666554052358031983475945141883253255167889650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (762591817236625854825433920290571910656961 : Int) * 24666554052358031983475945141883253255167889650625 = (762591817236625854825433920290571910656961 : Int) * 24666554052358031983475945141883253255167889650625 := rfl
  have hBridge19 : (q11EdgeS001G039082P01LogP1 * (q11EdgeS001G039082P01LogY ^ 2)) = q11EdgeS001G039082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P01LogY ^ 2) 1 q11EdgeS001G039082P01LogP1 q11EdgeS001G039082P01LogP2 q11EdgeS001G039082P01LogP1_exact hBridge19
theorem q11EdgeS001G039082P01LogP3_exact : (q11EdgeS001G039082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G039082P01LogP3 := by
  have hBridge1 : q11EdgeS001G039082P01LogP3 = N3.frac (665944768172272198935417927913587480554965620271742955658466209) (122507512988320028170934273762951239905785590994786716997161480500351390625) := rfl
  have hBridge2 : q11EdgeS001G039082P01LogP2 = N3.frac (762591817236625854825433920290571910656961) (24666554052358031983475945141883253255167889650625) := rfl
  have hBridge3 : q11EdgeS001G039082P01LogY = N3.frac (29551058063) (2228574313615) := rfl
  have hInt4 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29551058063 : Int) * (29551058063 : Int) * (4966543471304568374368225 : Int) = (873265032642797311969 : Int) * 2228574313615 * 2228574313615 := rfl
  have hBridge8 : (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) = N3.frac (873265032642797311969) (4966543471304568374368225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P01LogY ^ 2) = (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) := pow_two q11EdgeS001G039082P01LogY
  have hBridge10 : (q11EdgeS001G039082P01LogY ^ 2) = N3.frac (873265032642797311969) (4966543471304568374368225) := hBridge9.trans hBridge8
  have hInt11 : (24666554052358031983475945141883253255167889650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122507512988320028170934273762951239905785590994786716997161480500351390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (762591817236625854825433920290571910656961 : Int) * (873265032642797311969 : Int) * (122507512988320028170934273762951239905785590994786716997161480500351390625 : Int) = (665944768172272198935417927913587480554965620271742955658466209 : Int) * 24666554052358031983475945141883253255167889650625 * 4966543471304568374368225 := rfl
  have hBridge15 : (q11EdgeS001G039082P01LogP2 * (q11EdgeS001G039082P01LogY ^ 2)) = N3.frac (665944768172272198935417927913587480554965620271742955658466209) (122507512988320028170934273762951239905785590994786716997161480500351390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122507512988320028170934273762951239905785590994786716997161480500351390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122507512988320028170934273762951239905785590994786716997161480500351390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (665944768172272198935417927913587480554965620271742955658466209 : Int) * 122507512988320028170934273762951239905785590994786716997161480500351390625 = (665944768172272198935417927913587480554965620271742955658466209 : Int) * 122507512988320028170934273762951239905785590994786716997161480500351390625 := rfl
  have hBridge19 : (q11EdgeS001G039082P01LogP2 * (q11EdgeS001G039082P01LogY ^ 2)) = q11EdgeS001G039082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P01LogY ^ 2) 2 q11EdgeS001G039082P01LogP2 q11EdgeS001G039082P01LogP3 q11EdgeS001G039082P01LogP2_exact hBridge19
theorem q11EdgeS001G039082P01LogP4_exact : (q11EdgeS001G039082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G039082P01LogP4 := by
  have hBridge1 : q11EdgeS001G039082P01LogP4 = N3.frac (581546279716259370217003537347508131934097275157766417934750222297076925562617755521) (608438888817900449249636530269291870439529275616786115295996208628392985912068875003536984562890625) := rfl
  have hBridge2 : q11EdgeS001G039082P01LogP3 = N3.frac (665944768172272198935417927913587480554965620271742955658466209) (122507512988320028170934273762951239905785590994786716997161480500351390625) := rfl
  have hBridge3 : q11EdgeS001G039082P01LogY = N3.frac (29551058063) (2228574313615) := rfl
  have hInt4 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29551058063 : Int) * (29551058063 : Int) * (4966543471304568374368225 : Int) = (873265032642797311969 : Int) * 2228574313615 * 2228574313615 := rfl
  have hBridge8 : (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) = N3.frac (873265032642797311969) (4966543471304568374368225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P01LogY ^ 2) = (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) := pow_two q11EdgeS001G039082P01LogY
  have hBridge10 : (q11EdgeS001G039082P01LogY ^ 2) = N3.frac (873265032642797311969) (4966543471304568374368225) := hBridge9.trans hBridge8
  have hInt11 : (122507512988320028170934273762951239905785590994786716997161480500351390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (608438888817900449249636530269291870439529275616786115295996208628392985912068875003536984562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (665944768172272198935417927913587480554965620271742955658466209 : Int) * (873265032642797311969 : Int) * (608438888817900449249636530269291870439529275616786115295996208628392985912068875003536984562890625 : Int) = (581546279716259370217003537347508131934097275157766417934750222297076925562617755521 : Int) * 122507512988320028170934273762951239905785590994786716997161480500351390625 * 4966543471304568374368225 := rfl
  have hBridge15 : (q11EdgeS001G039082P01LogP3 * (q11EdgeS001G039082P01LogY ^ 2)) = N3.frac (581546279716259370217003537347508131934097275157766417934750222297076925562617755521) (608438888817900449249636530269291870439529275616786115295996208628392985912068875003536984562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (608438888817900449249636530269291870439529275616786115295996208628392985912068875003536984562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (608438888817900449249636530269291870439529275616786115295996208628392985912068875003536984562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (581546279716259370217003537347508131934097275157766417934750222297076925562617755521 : Int) * 608438888817900449249636530269291870439529275616786115295996208628392985912068875003536984562890625 = (581546279716259370217003537347508131934097275157766417934750222297076925562617755521 : Int) * 608438888817900449249636530269291870439529275616786115295996208628392985912068875003536984562890625 := rfl
  have hBridge19 : (q11EdgeS001G039082P01LogP3 * (q11EdgeS001G039082P01LogY ^ 2)) = q11EdgeS001G039082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P01LogY ^ 2) 3 q11EdgeS001G039082P01LogP3 q11EdgeS001G039082P01LogP4 q11EdgeS001G039082P01LogP3_exact hBridge19
theorem q11EdgeS001G039082P01LogP5_exact : (q11EdgeS001G039082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G039082P01LogP5 := by
  have hBridge1 : q11EdgeS001G039082P01LogP5 = N3.frac (507844030939716575240035152184983573978432406329366033534294640628699270235887268596479637911930809130849) (3021838190946349627418426290288848121964889442597504674719381264159568210680763277125565444061160287616219479536764150390625) := rfl
  have hBridge2 : q11EdgeS001G039082P01LogP4 = N3.frac (581546279716259370217003537347508131934097275157766417934750222297076925562617755521) (608438888817900449249636530269291870439529275616786115295996208628392985912068875003536984562890625) := rfl
  have hBridge3 : q11EdgeS001G039082P01LogY = N3.frac (29551058063) (2228574313615) := rfl
  have hInt4 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29551058063 : Int) * (29551058063 : Int) * (4966543471304568374368225 : Int) = (873265032642797311969 : Int) * 2228574313615 * 2228574313615 := rfl
  have hBridge8 : (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) = N3.frac (873265032642797311969) (4966543471304568374368225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P01LogY ^ 2) = (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) := pow_two q11EdgeS001G039082P01LogY
  have hBridge10 : (q11EdgeS001G039082P01LogY ^ 2) = N3.frac (873265032642797311969) (4966543471304568374368225) := hBridge9.trans hBridge8
  have hInt11 : (608438888817900449249636530269291870439529275616786115295996208628392985912068875003536984562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3021838190946349627418426290288848121964889442597504674719381264159568210680763277125565444061160287616219479536764150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (581546279716259370217003537347508131934097275157766417934750222297076925562617755521 : Int) * (873265032642797311969 : Int) * (3021838190946349627418426290288848121964889442597504674719381264159568210680763277125565444061160287616219479536764150390625 : Int) = (507844030939716575240035152184983573978432406329366033534294640628699270235887268596479637911930809130849 : Int) * 608438888817900449249636530269291870439529275616786115295996208628392985912068875003536984562890625 * 4966543471304568374368225 := rfl
  have hBridge15 : (q11EdgeS001G039082P01LogP4 * (q11EdgeS001G039082P01LogY ^ 2)) = N3.frac (507844030939716575240035152184983573978432406329366033534294640628699270235887268596479637911930809130849) (3021838190946349627418426290288848121964889442597504674719381264159568210680763277125565444061160287616219479536764150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3021838190946349627418426290288848121964889442597504674719381264159568210680763277125565444061160287616219479536764150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3021838190946349627418426290288848121964889442597504674719381264159568210680763277125565444061160287616219479536764150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (507844030939716575240035152184983573978432406329366033534294640628699270235887268596479637911930809130849 : Int) * 3021838190946349627418426290288848121964889442597504674719381264159568210680763277125565444061160287616219479536764150390625 = (507844030939716575240035152184983573978432406329366033534294640628699270235887268596479637911930809130849 : Int) * 3021838190946349627418426290288848121964889442597504674719381264159568210680763277125565444061160287616219479536764150390625 := rfl
  have hBridge19 : (q11EdgeS001G039082P01LogP4 * (q11EdgeS001G039082P01LogY ^ 2)) = q11EdgeS001G039082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P01LogY ^ 2) 4 q11EdgeS001G039082P01LogP4 q11EdgeS001G039082P01LogP5 q11EdgeS001G039082P01LogP4_exact hBridge19
theorem q11EdgeS001G039082P01LogP6_exact : (q11EdgeS001G039082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G039082P01LogP6 := by
  have hBridge1 : q11EdgeS001G039082P01LogP6 = N3.frac (443482434256021363135471188500953687427327421022805837782915750869785676113489490263797650900037289803468292236192938394831681) (15008090738583400398758615272248384848683609835950877285451731524908576815695385651768827212156140269992673890788399145406541641717764100371337890625) := rfl
  have hBridge2 : q11EdgeS001G039082P01LogP5 = N3.frac (507844030939716575240035152184983573978432406329366033534294640628699270235887268596479637911930809130849) (3021838190946349627418426290288848121964889442597504674719381264159568210680763277125565444061160287616219479536764150390625) := rfl
  have hBridge3 : q11EdgeS001G039082P01LogY = N3.frac (29551058063) (2228574313615) := rfl
  have hInt4 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29551058063 : Int) * (29551058063 : Int) * (4966543471304568374368225 : Int) = (873265032642797311969 : Int) * 2228574313615 * 2228574313615 := rfl
  have hBridge8 : (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) = N3.frac (873265032642797311969) (4966543471304568374368225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P01LogY ^ 2) = (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) := pow_two q11EdgeS001G039082P01LogY
  have hBridge10 : (q11EdgeS001G039082P01LogY ^ 2) = N3.frac (873265032642797311969) (4966543471304568374368225) := hBridge9.trans hBridge8
  have hInt11 : (3021838190946349627418426290288848121964889442597504674719381264159568210680763277125565444061160287616219479536764150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15008090738583400398758615272248384848683609835950877285451731524908576815695385651768827212156140269992673890788399145406541641717764100371337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (507844030939716575240035152184983573978432406329366033534294640628699270235887268596479637911930809130849 : Int) * (873265032642797311969 : Int) * (15008090738583400398758615272248384848683609835950877285451731524908576815695385651768827212156140269992673890788399145406541641717764100371337890625 : Int) = (443482434256021363135471188500953687427327421022805837782915750869785676113489490263797650900037289803468292236192938394831681 : Int) * 3021838190946349627418426290288848121964889442597504674719381264159568210680763277125565444061160287616219479536764150390625 * 4966543471304568374368225 := rfl
  have hBridge15 : (q11EdgeS001G039082P01LogP5 * (q11EdgeS001G039082P01LogY ^ 2)) = N3.frac (443482434256021363135471188500953687427327421022805837782915750869785676113489490263797650900037289803468292236192938394831681) (15008090738583400398758615272248384848683609835950877285451731524908576815695385651768827212156140269992673890788399145406541641717764100371337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15008090738583400398758615272248384848683609835950877285451731524908576815695385651768827212156140269992673890788399145406541641717764100371337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15008090738583400398758615272248384848683609835950877285451731524908576815695385651768827212156140269992673890788399145406541641717764100371337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (443482434256021363135471188500953687427327421022805837782915750869785676113489490263797650900037289803468292236192938394831681 : Int) * 15008090738583400398758615272248384848683609835950877285451731524908576815695385651768827212156140269992673890788399145406541641717764100371337890625 = (443482434256021363135471188500953687427327421022805837782915750869785676113489490263797650900037289803468292236192938394831681 : Int) * 15008090738583400398758615272248384848683609835950877285451731524908576815695385651768827212156140269992673890788399145406541641717764100371337890625 := rfl
  have hBridge19 : (q11EdgeS001G039082P01LogP5 * (q11EdgeS001G039082P01LogY ^ 2)) = q11EdgeS001G039082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P01LogY ^ 2) 5 q11EdgeS001G039082P01LogP5 q11EdgeS001G039082P01LogP6 q11EdgeS001G039082P01LogP5_exact hBridge19
def q11EdgeS001G039082P01LogPositive : QI := ⟨((388351921911 : Rat) / 274877906944), ((776703843823 : Rat) / 549755813888)⟩
theorem q11EdgeS001G039082P01LogPositive_exact : logPos q11EdgeS001G039082P01LogArgument q11EdgeS001G039082P01LogK = q11EdgeS001G039082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G039082P01LogArgument q11EdgeS001G039082P01LogK q11EdgeS001G039082P01LogDown q11EdgeS001G039082P01LogUp q11EdgeS001G039082P01LogY q11EdgeS001G039082P01LogH0 q11EdgeS001G039082P01LogP6 q11EdgeS001G039082P01LogPositive
    q11EdgeS001G039082P01LogDown_exact q11EdgeS001G039082P01LogUp_exact q11EdgeS001G039082P01LogY_exact q11EdgeS001G039082P01LogH0_exact q11EdgeS001G039082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P01LogDown = N3.frac (1129062685839) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G039082P01LogUp = N3.frac (70566417865) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G039082P01LogY = N3.frac (29551058063) (2228574313615) := rfl
  have hBridge7 : q11EdgeS001G039082P01LogH0 = N3.frac (2094256616137716188157008454254568722767619170957415254505709179045072435533655741450232657777504899987583819370292995530210812) (2094133866325820291800969419170171748521668383720070739580531216062580770001768951048016852734384079318040099318977556220703125) := rfl
  have hBridge8 : q11EdgeS001G039082P01LogP6 = N3.frac (443482434256021363135471188500953687427327421022805837782915750869785676113489490263797650900037289803468292236192938394831681) (15008090738583400398758615272248384848683609835950877285451731524908576815695385651768827212156140269992673890788399145406541641717764100371337890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1129062685839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1129062685838 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G039082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2228574313615 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2228574313614 rfl
  have hInt15 : (0 : Int) * 2228574313615 ≤ (29551058063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29551058063 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G039082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2094133866325820291800969419170171748521668383720070739580531216062580770001768951048016852734384079318040099318977556220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4666932943764991118752184435518770727343341509203603088759927767853747202392190422417652692489482535475984931626836836298143540249560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29551058063 : Int) * (2094256616137716188157008454254568722767619170957415254505709179045072435533655741450232657777504899987583819370292995530210812 : Int) * (4666932943764991118752184435518770727343341509203603088759927767853747202392190422417652692489482535475984931626836836298143540249560546875 : Int) = (61887498862307553880442789792058639709529664177234501486300134314952998436495885206249141094841855834800097425290832408235459176042377156 : Int) * 2228574313615 * 2094133866325820291800969419170171748521668383720070739580531216062580770001768951048016852734384079318040099318977556220703125 := rfl
  have hBridge21 : (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogH0) = N3.frac (61887498862307553880442789792058639709529664177234501486300134314952998436495885206249141094841855834800097425290832408235459176042377156) (4666932943764991118752184435518770727343341509203603088759927767853747202392190422417652692489482535475984931626836836298143540249560546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4666932943764991118752184435518770727343341509203603088759927767853747202392190422417652692489482535475984931626836836298143540249560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4666932943764991118752184435518770727343341509203603088759927767853747202392190422417652692489482535475984931626836836298143540249560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (61887498862307553880442789792058639709529664177234501486300134314952998436495885206249141094841855834800097425290832408235459176042377156 : Int) * (4666932943764991118752184435518770727343341509203603088759927767853747202392190422417652692489482535475984931626836836298143540249560546875 : Int) = (123774997724615107760885579584117279419059328354469002972600268629905996872991770412498282189683711669600194850581664816470918352084754312 : Int) * 1 * 4666932943764991118752184435518770727343341509203603088759927767853747202392190422417652692489482535475984931626836836298143540249560546875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogH0)) = N3.frac (123774997724615107760885579584117279419059328354469002972600268629905996872991770412498282189683711669600194850581664816470918352084754312) (4666932943764991118752184435518770727343341509203603088759927767853747202392190422417652692489482535475984931626836836298143540249560546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15008090738583400398758615272248384848683609835950877285451731524908576815695385651768827212156140269992673890788399145406541641717764100371337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33446645516410139941096198328418800621947441426454689097282687008336388852664846437813433514984404286406583997242288096679036119322081379537542306218851318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29551058063 : Int) * (443482434256021363135471188500953687427327421022805837782915750869785676113489490263797650900037289803468292236192938394831681 : Int) * (33446645516410139941096198328418800621947441426454689097282687008336388852664846437813433514984404286406583997242288096679036119322081379537542306218851318359375 : Int) = (13105375164620267509384716826255300348038905711556982159498302543390279267195440104325757568630006159847449362651189632576253024342893903 : Int) * 2228574313615 * 15008090738583400398758615272248384848683609835950877285451731524908576815695385651768827212156140269992673890788399145406541641717764100371337890625 := rfl
  have hBridge31 : (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogP6) = N3.frac (13105375164620267509384716826255300348038905711556982159498302543390279267195440104325757568630006159847449362651189632576253024342893903) (33446645516410139941096198328418800621947441426454689097282687008336388852664846437813433514984404286406583997242288096679036119322081379537542306218851318359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2228574313615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (29551058063 : Int) * (29551058063 : Int) * (4966543471304568374368225 : Int) = (873265032642797311969 : Int) * 2228574313615 * 2228574313615 := rfl
  have hBridge36 : (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) = N3.frac (873265032642797311969) (4966543471304568374368225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G039082P01LogY ^ 2) = (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogY) := pow_two q11EdgeS001G039082P01LogY
  have hBridge38 : (q11EdgeS001G039082P01LogY ^ 2) = N3.frac (873265032642797311969) (4966543471304568374368225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4966543471304568374368225 - (873265032642797311969 : Int) * 1) * (4966543471304568374368225 : Int) = (4965670206271925577056256 : Int) * 1 * 4966543471304568374368225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G039082P01LogY ^ 2)) = N3.frac (4965670206271925577056256) (4966543471304568374368225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33446645516410139941096198328418800621947441426454689097282687008336388852664846437813433514984404286406583997242288096679036119322081379537542306218851318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4966543471304568374368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33440764608257934052032434186036788697733281928865077097749515734307677512969671953548203502277449354350317428923159148226061868163681344133083326054400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4965670206271925577056256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13105375164620267509384716826255300348038905711556982159498302543390279267195440104325757568630006159847449362651189632576253024342893903 : Int) * 4966543471304568374368225 * (33440764608257934052032434186036788697733281928865077097749515734307677512969671953548203502277449354350317428923159148226061868163681344133083326054400000000000 : Int) = (13105375164620267509384716826255300348038905711556982159498302543390279267195440104325757568630006159847449362651189632576253024342893903 : Int) * 33446645516410139941096198328418800621947441426454689097282687008336388852664846437813433514984404286406583997242288096679036119322081379537542306218851318359375 * (4965670206271925577056256 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogP6) / ((1 : Rat) - (q11EdgeS001G039082P01LogY ^ 2))) = N3.frac (13105375164620267509384716826255300348038905711556982159498302543390279267195440104325757568630006159847449362651189632576253024342893903) (33440764608257934052032434186036788697733281928865077097749515734307677512969671953548203502277449354350317428923159148226061868163681344133083326054400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33440764608257934052032434186036788697733281928865077097749515734307677512969671953548203502277449354350317428923159148226061868163681344133083326054400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16720382304128967026016217093018394348866640964432538548874757867153838756484835976774101751138724677175158714461579574113030934081840672066541663027200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (13105375164620267509384716826255300348038905711556982159498302543390279267195440104325757568630006159847449362651189632576253024342893903 : Int) * (16720382304128967026016217093018394348866640964432538548874757867153838756484835976774101751138724677175158714461579574113030934081840672066541663027200000000000 : Int) = (13105375164620267509384716826255300348038905711556982159498302543390279267195440104325757568630006159847449362651189632576253024342893903 : Int) * 1 * 33440764608257934052032434186036788697733281928865077097749515734307677512969671953548203502277449354350317428923159148226061868163681344133083326054400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogP6) / ((1 : Rat) - (q11EdgeS001G039082P01LogY ^ 2)))) = N3.frac (13105375164620267509384716826255300348038905711556982159498302543390279267195440104325757568630006159847449362651189632576253024342893903) (16720382304128967026016217093018394348866640964432538548874757867153838756484835976774101751138724677175158714461579574113030934081840672066541663027200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G039082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G039082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G039082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G039082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((70566417865 : Int) * 1099511627776 - (1129062685839 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G039082P01LogUp - q11EdgeS001G039082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1129062685839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1129062685839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1129062685839 : Int) = (1 : Int) * 1099511627776 * (1129062685839 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G039082P01LogUp - q11EdgeS001G039082P01LogDown) / q11EdgeS001G039082P01LogDown) = N3.frac (1) (1129062685839) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4666932943764991118752184435518770727343341509203603088759927767853747202392190422417652692489482535475984931626836836298143540249560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16720382304128967026016217093018394348866640964432538548874757867153838756484835976774101751138724677175158714461579574113030934081840672066541663027200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (351128028386708307546340558953386281326199460253083309526369915210230613886181555512256136773913218220678333003693171056373649615718654113397374923571200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((123774997724615107760885579584117279419059328354469002972600268629905996872991770412498282189683711669600194850581664816470918352084754312 : Int) * 16720382304128967026016217093018394348866640964432538548874757867153838756484835976774101751138724677175158714461579574113030934081840672066541663027200000000000 - (13105375164620267509384716826255300348038905711556982159498302543390279267195440104325757568630006159847449362651189632576253024342893903 : Int) * 4666932943764991118752184435518770727343341509203603088759927767853747202392190422417652692489482535475984931626836836298143540249560546875) * (351128028386708307546340558953386281326199460253083309526369915210230613886181555512256136773913218220678333003693171056373649615718654113397374923571200000000000 : Int) = (9312512401249948804652931321495557852906345129476039083277337152994734587036971577889430085063419138689510274355430102852006444150651873297327296019954222903429 : Int) * 4666932943764991118752184435518770727343341509203603088759927767853747202392190422417652692489482535475984931626836836298143540249560546875 * 16720382304128967026016217093018394348866640964432538548874757867153838756484835976774101751138724677175158714461579574113030934081840672066541663027200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogP6) / ((1 : Rat) - (q11EdgeS001G039082P01LogY ^ 2))))) = N3.frac (9312512401249948804652931321495557852906345129476039083277337152994734587036971577889430085063419138689510274355430102852006444150651873297327296019954222903429) (351128028386708307546340558953386281326199460253083309526369915210230613886181555512256136773913218220678333003693171056373649615718654113397374923571200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G039082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (351128028386708307546340558953386281326199460253083309526369915210230613886181555512256136773913218220678333003693171056373649615718654113397374923571200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3428984652213948315882232021029162903576166604034016694593456203224908338732241753049376335682746271686311845739191123597398922028502481576146239488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((9312512401249948804652931321495557852906345129476039083277337152994734587036971577889430085063419138689510274355430102852006444150651873297327296019954222903429 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 351128028386708307546340558953386281326199460253083309526369915210230613886181555512256136773913218220678333003693171056373649615718654113397374923571200000000000) * (3428984652213948315882232021029162903576166604034016694593456203224908338732241753049376335682746271686311845739191123597398922028502481576146239488000000000000000000000 : Int) = (4844524591649302339074642305040454914601671865894659525878520269967371295929427883919966789199464429401532587817822998355268655281442318218448812891233648971139586145117 : Int) * 351128028386708307546340558953386281326199460253083309526369915210230613886181555512256136773913218220678333003693171056373649615718654113397374923571200000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogP6) / ((1 : Rat) - (q11EdgeS001G039082P01LogY ^ 2))))) + ((q11EdgeS001G039082P01LogK : Rat) * L2.lo)) = N3.frac (4844524591649302339074642305040454914601671865894659525878520269967371295929427883919966789199464429401532587817822998355268655281442318218448812891233648971139586145117) (3428984652213948315882232021029162903576166604034016694593456203224908338732241753049376335682746271686311845739191123597398922028502481576146239488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4666932943764991118752184435518770727343341509203603088759927767853747202392190422417652692489482535475984931626836836298143540249560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16720382304128967026016217093018394348866640964432538548874757867153838756484835976774101751138724677175158714461579574113030934081840672066541663027200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (70225605677341661509268111790677256265239892050616661905273983042046122777236311102451227354782643644135666600738634211274729923143730822679474984714240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((123774997724615107760885579584117279419059328354469002972600268629905996872991770412498282189683711669600194850581664816470918352084754312 : Int) * 16720382304128967026016217093018394348866640964432538548874757867153838756484835976774101751138724677175158714461579574113030934081840672066541663027200000000000 + (13105375164620267509384716826255300348038905711556982159498302543390279267195440104325757568630006159847449362651189632576253024342893903 : Int) * 4666932943764991118752184435518770727343341509203603088759927767853747202392190422417652692489482535475984931626836836298143540249560546875) * (70225605677341661509268111790677256265239892050616661905273983042046122777236311102451227354782643644135666600738634211274729923143730822679474984714240000000000 : Int) = (1862502480249989760930696349450494380828347857516548361178390957406923996057534101319250495358528269434778391234662512622144007404776644652379099729395324889471 : Int) * 4666932943764991118752184435518770727343341509203603088759927767853747202392190422417652692489482535475984931626836836298143540249560546875 * 16720382304128967026016217093018394348866640964432538548874757867153838756484835976774101751138724677175158714461579574113030934081840672066541663027200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogP6) / ((1 : Rat) - (q11EdgeS001G039082P01LogY ^ 2))))) = N3.frac (1862502480249989760930696349450494380828347857516548361178390957406923996057534101319250495358528269434778391234662512622144007404776644652379099729395324889471) (70225605677341661509268111790677256265239892050616661905273983042046122777236311102451227354782643644135666600738634211274729923143730822679474984714240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (70225605677341661509268111790677256265239892050616661905273983042046122777236311102451227354782643644135666600738634211274729923143730822679474984714240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1129062685839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (70225605677341661509268111790677256265239892050616661905273983042046122777236311102451227354782643644135666600738634211274729923143730822679474984714240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1862502480249989760930696349450494380828347857516548361178390957406923996057534101319250495358528269434778391234662512622144007404776644652379099729395324889471 : Int) * 1129062685839 + (1 : Int) * 70225605677341661509268111790677256265239892050616661905273983042046122777236311102451227354782643644135666600738634211274729923143730822679474984714240000000000) * (70225605677341661509268111790677256265239892050616661905273983042046122777236311102451227354782643644135666600738634211274729923143730822679474984714240000000000 : Int) = (1862502480312187906842459802238147685393838952224715838691354861861792475927995384136261930661589970686125544111524620005536388419129733694642053549555324889471 : Int) * 70225605677341661509268111790677256265239892050616661905273983042046122777236311102451227354782643644135666600738634211274729923143730822679474984714240000000000 * 1129062685839 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogP6) / ((1 : Rat) - (q11EdgeS001G039082P01LogY ^ 2))))) + ((q11EdgeS001G039082P01LogUp - q11EdgeS001G039082P01LogDown) / q11EdgeS001G039082P01LogDown)) = N3.frac (1862502480312187906842459802238147685393838952224715838691354861861792475927995384136261930661589970686125544111524620005536388419129733694642053549555324889471) (70225605677341661509268111790677256265239892050616661905273983042046122777236311102451227354782643644135666600738634211274729923143730822679474984714240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G039082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (70225605677341661509268111790677256265239892050616661905273983042046122777236311102451227354782643644135666600738634211274729923143730822679474984714240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3428984652213948315882232021029162903576166604034016694593456203224908338732241753049376335682746271686311845739191123597398922028502481576146239488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1862502480312187906842459802238147685393838952224715838691354861861792475927995384136261930661589970686125544111524620005536388419129733694642053549555324889471 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 70225605677341661509268111790677256265239892050616661905273983042046122777236311102451227354782643644135666600738634211274729923143730822679474984714240000000000) * (3428984652213948315882232021029162903576166604034016694593456203224908338732241753049376335682746271686311845739191123597398922028502481576146239488000000000000000000000 : Int) = (4844524591652339357924853474439562309027018845870775860574143669155070460105753520377118554785566908168775065549756781886684985007539809793533092881070169574369280967843 : Int) * 70225605677341661509268111790677256265239892050616661905273983042046122777236311102451227354782643644135666600738634211274729923143730822679474984714240000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogP6) / ((1 : Rat) - (q11EdgeS001G039082P01LogY ^ 2))))) + ((q11EdgeS001G039082P01LogUp - q11EdgeS001G039082P01LogDown) / q11EdgeS001G039082P01LogDown)) + ((q11EdgeS001G039082P01LogK : Rat) * L2.hi)) = N3.frac (4844524591652339357924853474439562309027018845870775860574143669155070460105753520377118554785566908168775065549756781886684985007539809793533092881070169574369280967843) (3428984652213948315882232021029162903576166604034016694593456203224908338732241753049376335682746271686311845739191123597398922028502481576146239488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3428984652213948315882232021029162903576166604034016694593456203224908338732241753049376335682746271686311845739191123597398922028502481576146239488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1553407687644 : Int) * 3428984652213948315882232021029162903576166604034016694593456203224908338732241753049376335682746271686311845739191123597398922028502481576146239488000000000000000000000 ≤ (4844524591649302339074642305040454914601671865894659525878520269967371295929427883919966789199464429401532587817822998355268655281442318218448812891233648971139586145117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2751112832778126767578585551985401318682237978283261160442781861238711396425280731294578830894256324281715451844747632974968944100592223934839734729874008128569623969792 rfl
  have hInt114 : (4844524591649302339074642305040454914601671865894659525878520269967371295929427883919966789199464429401532587817822998355268655281442318218448812891233648971139586145117 : Int) * 1099511627776 < ((1553407687644 : Int)+1) * 3428984652213948315882232021029162903576166604034016694593456203224908338732241753049376335682746271686311845739191123597398922028502481576146239488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 677871819435821548303646469043761584893928625750755534150674341986196942306961021754797504788489947404596393894443490622429977927910257641306504758125991871430376030207 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogP6) / ((1 : Rat) - (q11EdgeS001G039082P01LogY ^ 2))))) + ((q11EdgeS001G039082P01LogK : Rat) * L2.lo))) = N3.frac (1553407687644) 1099511627776 := root129_rdn_cert (1553407687644 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3428984652213948315882232021029162903576166604034016694593456203224908338732241753049376335682746271686311845739191123597398922028502481576146239488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1553407687646 : Int)-1) * 3428984652213948315882232021029162903576166604034016694593456203224908338732241753049376335682746271686311845739191123597398922028502481576146239488000000000000000000000 < (4844524591652339357924853474439562309027018845870775860574143669155070460105753520377118554785566908168775065549756781886684985007539809793533092881070169574369280967843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2661365720146257239045404577007564482251420138176953609790669817720269881335186434493117608130764570525350512979546841266559211863452558372790999831117205483753641607167 rfl
  have hInt118 : (4844524591652339357924853474439562309027018845870775860574143669155070460105753520377118554785566908168775065549756781886684985007539809793533092881070169574369280967843 : Int) * 1099511627776 ≤ (1553407687646 : Int) * 3428984652213948315882232021029162903576166604034016694593456203224908338732241753049376335682746271686311845739191123597398922028502481576146239488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 767618932067691076836827444021598421324746465857063084802786385504638457397055318556258727551981701160961332759644282330839710165049923203355239656882794516246358392832 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogP6) / ((1 : Rat) - (q11EdgeS001G039082P01LogY ^ 2))))) + ((q11EdgeS001G039082P01LogUp - q11EdgeS001G039082P01LogDown) / q11EdgeS001G039082P01LogDown)) + ((q11EdgeS001G039082P01LogK : Rat) * L2.hi))) = N3.frac (1553407687646) 1099511627776 := root129_rup_cert (1553407687646 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G039082P01LogPositive.lo = N3.frac (388351921911) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G039082P01LogPositive.hi = N3.frac (776703843823) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1553407687644 : Int) * 274877906944 = (388351921911 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogP6) / ((1 : Rat) - (q11EdgeS001G039082P01LogY ^ 2))))) + ((q11EdgeS001G039082P01LogK : Rat) * L2.lo))) = q11EdgeS001G039082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1553407687646 : Int) * 549755813888 = (776703843823 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082P01LogY * q11EdgeS001G039082P01LogP6) / ((1 : Rat) - (q11EdgeS001G039082P01LogY ^ 2))))) + ((q11EdgeS001G039082P01LogUp - q11EdgeS001G039082P01LogDown) / q11EdgeS001G039082P01LogDown)) + ((q11EdgeS001G039082P01LogK : Rat) * L2.hi))) = q11EdgeS001G039082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G039082P01LogValue : QI := ⟨((388351921911 : Rat) / 274877906944), ((776703843823 : Rat) / 549755813888)⟩
theorem q11EdgeS001G039082P01LogValue_exact : logI q11EdgeS001G039082P01LogArgument = q11EdgeS001G039082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G039082P01LogArgument q11EdgeS001G039082P01LogK q11EdgeS001G039082P01LogPositive q11EdgeS001G039082P01LogValue q11EdgeS001G039082P01LogK_exact q11EdgeS001G039082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P01LogArgument = N3.frac (25863642517922495976174656340717590536281649) (6296677775677702939479155152723129506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6296677775677702939479155152723129506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6296677775677702939479155152723129506249999 rfl
  have hInt7 : (0 : Int) * 6296677775677702939479155152723129506250000 < (25863642517922495976174656340717590536281649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25863642517922495976174656340717590536281648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G039082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082P01LogPositive.lo = N3.frac (388351921911) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G039082P01LogPositive.hi = N3.frac (776703843823) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G039082P01LogValue.lo = N3.frac (388351921911) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G039082P01LogValue.hi = N3.frac (776703843823) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (388351921911 : Int) * 274877906944 = (388351921911 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G039082P01LogPositive.lo = q11EdgeS001G039082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (776703843823 : Int) * 549755813888 = (776703843823 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G039082P01LogPositive.hi = q11EdgeS001G039082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G039082P01AtanMagnitude : Rat := ((5073606086924607494407 : Rat) / 349519373775000000000)
def q11EdgeS001G039082P01AtanReduced : Rat := ((349519373775000000000 : Rat) / 5073606086924607494407)
def q11EdgeS001G039082P01AtanRatio : Rat := ((349519373775000000000 : Rat) / 5073606086924607494407)
def q11EdgeS001G039082P01AtanDown : Rat := ((75745063573 : Rat) / 1099511627776)
def q11EdgeS001G039082P01AtanUp : Rat := ((37872531787 : Rat) / 549755813888)
def q11EdgeS001G039082P01AtanIndex : Nat := 0
theorem q11EdgeS001G039082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G039082P01AtanArgument = q11EdgeS001G039082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G039082P01AtanArgument = N3.frac (5073606086924607494407) (349519373775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (349519373775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349519373774999999999 rfl
  have hInt5 : (0 : Int) * 349519373775000000000 ≤ (5073606086924607494407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5073606086924607494407 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G039082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G039082P01AtanMagnitude = N3.frac (5073606086924607494407) (349519373775000000000) := rfl
  have hInt8 : (349519373775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (349519373775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5073606086924607494407 : Int) * 349519373775000000000 = (5073606086924607494407 : Int) * 349519373775000000000 := rfl
  have hBridge11 : q11EdgeS001G039082P01AtanArgument = q11EdgeS001G039082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G039082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G039082P01AtanMagnitude = q11EdgeS001G039082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G039082P01AtanMagnitude = N3.frac (5073606086924607494407) (349519373775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (349519373775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349519373774999999999 rfl
  have hInt5 : (1 : Int) * 349519373775000000000 < (5073606086924607494407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4724086713149607494406 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G039082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (349519373775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5073606086924607494407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5073606086924607494407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 349519373775000000000 * (5073606086924607494407 : Int) = (349519373775000000000 : Int) * 1 * (5073606086924607494407 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G039082P01AtanMagnitude) = N3.frac (349519373775000000000) (5073606086924607494407) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G039082P01AtanReduced = N3.frac (349519373775000000000) (5073606086924607494407) := rfl
  have hInt14 : (5073606086924607494407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5073606086924607494407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (349519373775000000000 : Int) * 5073606086924607494407 = (349519373775000000000 : Int) * 5073606086924607494407 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G039082P01AtanMagnitude) = q11EdgeS001G039082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G039082P01AtanIndex_exact : atIdx q11EdgeS001G039082P01AtanReduced = q11EdgeS001G039082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G039082P01AtanReduced = N3.frac (349519373775000000000) (5073606086924607494407) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5073606086924607494407 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5073606086924607494406 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (349519373775000000000 : Int) * 8 < (1 : Int) * 5073606086924607494407 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2277451096724607494406 rfl
  have hBridge13 : q11EdgeS001G039082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G039082P01AtanIndex]
theorem q11EdgeS001G039082P01AtanRatio_exact : (q11EdgeS001G039082P01AtanReduced - (q11EdgeS001G039082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G039082P01AtanReduced * ((q11EdgeS001G039082P01AtanIndex : Rat) / 4)) = q11EdgeS001G039082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G039082P01AtanReduced = N3.frac (349519373775000000000) (5073606086924607494407) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G039082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G039082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G039082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G039082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5073606086924607494407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5073606086924607494407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((349519373775000000000 : Int) * 1 - (0 : Int) * 5073606086924607494407) * (5073606086924607494407 : Int) = (349519373775000000000 : Int) * 5073606086924607494407 * 1 := rfl
  have hBridge16 : (q11EdgeS001G039082P01AtanReduced - ((q11EdgeS001G039082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (349519373775000000000) (5073606086924607494407) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5073606086924607494407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (349519373775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5073606086924607494407 * 1 := rfl
  have hBridge22 : (q11EdgeS001G039082P01AtanReduced * ((q11EdgeS001G039082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G039082P01AtanReduced * ((q11EdgeS001G039082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5073606086924607494407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5073606086924607494407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (349519373775000000000 : Int) * 1 * (5073606086924607494407 : Int) = (349519373775000000000 : Int) * 5073606086924607494407 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082P01AtanReduced - ((q11EdgeS001G039082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082P01AtanReduced * ((q11EdgeS001G039082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (349519373775000000000) (5073606086924607494407) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G039082P01AtanRatio = N3.frac (349519373775000000000) (5073606086924607494407) := rfl
  have hInt35 : (5073606086924607494407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5073606086924607494407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (349519373775000000000 : Int) * 5073606086924607494407 = (349519373775000000000 : Int) * 5073606086924607494407 := rfl
  have hBridge38 : ((q11EdgeS001G039082P01AtanReduced - ((q11EdgeS001G039082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082P01AtanReduced * ((q11EdgeS001G039082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G039082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G039082P01AtanDown_exact : rdn q11EdgeS001G039082P01AtanRatio = q11EdgeS001G039082P01AtanDown := by
  have hBridge1 : q11EdgeS001G039082P01AtanRatio = N3.frac (349519373775000000000) (5073606086924607494407) := rfl
  have hInt2 : 0 < (5073606086924607494407 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (75745063573 : Int) * 5073606086924607494407 ≤ (349519373775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134257252469543063789 rfl
  have hInt4 : (349519373775000000000 : Int) * 1099511627776 < ((75745063573 : Int)+1) * 5073606086924607494407 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4939348834455064430617 rfl
  have hBridge5 : (rdn q11EdgeS001G039082P01AtanRatio) = N3.frac (75745063573) 1099511627776 := root129_rdn_cert (75745063573 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082P01AtanDown = N3.frac (75745063573) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75745063573 : Int) * 1099511627776 = (75745063573 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G039082P01AtanRatio) = q11EdgeS001G039082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G039082P01AtanUp_exact : rup q11EdgeS001G039082P01AtanRatio = q11EdgeS001G039082P01AtanUp := by
  have hBridge1 : q11EdgeS001G039082P01AtanRatio = N3.frac (349519373775000000000) (5073606086924607494407) := rfl
  have hInt2 : 0 < (5073606086924607494407 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((75745063574 : Int)-1) * 5073606086924607494407 < (349519373775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134257252469543063788 rfl
  have hInt4 : (349519373775000000000 : Int) * 1099511627776 ≤ (75745063574 : Int) * 5073606086924607494407 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4939348834455064430618 rfl
  have hBridge5 : (rup q11EdgeS001G039082P01AtanRatio) = N3.frac (75745063574) 1099511627776 := root129_rup_cert (75745063574 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082P01AtanUp = N3.frac (37872531787) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75745063574 : Int) * 549755813888 = (37872531787 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G039082P01AtanRatio) = q11EdgeS001G039082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G039082P01AtanH0 : Rat := ((8933381667243608958794715383805070963236615367847563466164715569592210266480451673345466667512595047226433685654949957160253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G039082P01AtanH1 : Rat := ((2460063840765910500034832650632295465277046637672283217520188998901614781346693983408008037180013403 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G039082P01AtanH2 : Rat := ((1220289655163338559768719606426573210043865356847129082216345569896280302413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G039082P01AtanH3 : Rat := ((144156664790532580177780647872582162536093871469199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G039082P01AtanH4 : Rat := ((13246548183859820618030975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G039082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082P01AtanP1 : Rat := ((5737314655677811526329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G039082P01AtanP2 : Rat := ((32916779458255405032130008568214448660216241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G039082P01AtanP3 : Rat := ((188853921203563068550235413848034471874589038318884234411404909289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G039082P01AtanP4 : Rat := ((1083514369903424995994239023777568041503870240287213699269543876353374316785420880170081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G039082P01AtanP5 : Rat := ((6216462874084429693074709043551560448377331286421592074065753181812210353608323602372598305399804211729562649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G039082P01AtanP6 : Rat := ((35665803553961608374445409634105858546430896681900949245542395559928790900570889675903175661561588881235382858178498639090318485521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G039082P01AtanH6_exact : hsum (-q11EdgeS001G039082P01AtanDown ^ 2) 6 0 = q11EdgeS001G039082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G039082P01AtanDown = N3.frac (75745063573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75745063573 : Int) * (75745063573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5737314655677811526329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P01AtanDown ^ 2) = (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) := pow_two q11EdgeS001G039082P01AtanDown
  have hBridge8 : (q11EdgeS001G039082P01AtanDown ^ 2) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P01AtanDown ^ 2)) = N3.frac (-5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G039082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G039082P01AtanH5_exact : hsum (-q11EdgeS001G039082P01AtanDown ^ 2) 5 1 = q11EdgeS001G039082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G039082P01AtanDown = N3.frac (75745063573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75745063573 : Int) * (75745063573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5737314655677811526329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P01AtanDown ^ 2) = (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) := pow_two q11EdgeS001G039082P01AtanDown
  have hBridge8 : (q11EdgeS001G039082P01AtanDown ^ 2) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P01AtanDown ^ 2)) = N3.frac (-5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5737314655677811526329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P01AtanDown ^ 2)) * q11EdgeS001G039082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082P01AtanDown ^ 2)) * q11EdgeS001G039082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082P01AtanDown ^ 2)) * q11EdgeS001G039082P01AtanH6)) = q11EdgeS001G039082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P01AtanDown ^ 2) 5 0 q11EdgeS001G039082P01AtanH6 q11EdgeS001G039082P01AtanH5 q11EdgeS001G039082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8b81fc7e08aa6dee : q11EdgeS001G039082P01AtanH4 = N3.frac (13246548183859820618030975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G039082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P01AtanH4_exact : hsum (-q11EdgeS001G039082P01AtanDown ^ 2) 4 2 = q11EdgeS001G039082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G039082P01AtanDown = N3.frac (75745063573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75745063573 : Int) * (75745063573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5737314655677811526329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P01AtanDown ^ 2) = (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) := pow_two q11EdgeS001G039082P01AtanDown
  have hBridge8 : (q11EdgeS001G039082P01AtanDown ^ 2) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P01AtanDown ^ 2)) = N3.frac (-5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P01AtanH4 = N3.frac (13246548183859820618030975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8b81fc7e08aa6dee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5737314655677811526329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5737314655677811526329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P01AtanDown ^ 2)) * q11EdgeS001G039082P01AtanH5) = N3.frac (-5737314655677811526329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5737314655677811526329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13246548183859820618030975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082P01AtanDown ^ 2)) * q11EdgeS001G039082P01AtanH5)) = N3.frac (13246548183859820618030975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13246548183859820618030975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13246548183859820618030975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082P01AtanDown ^ 2)) * q11EdgeS001G039082P01AtanH5)) = q11EdgeS001G039082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P01AtanDown ^ 2) 4 1 q11EdgeS001G039082P01AtanH5 q11EdgeS001G039082P01AtanH4 q11EdgeS001G039082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6803c843c727088a : q11EdgeS001G039082P01AtanH3 = N3.frac (144156664790532580177780647872582162536093871469199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G039082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P01AtanH3_exact : hsum (-q11EdgeS001G039082P01AtanDown ^ 2) 3 3 = q11EdgeS001G039082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G039082P01AtanDown = N3.frac (75745063573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75745063573 : Int) * (75745063573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5737314655677811526329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P01AtanDown ^ 2) = (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) := pow_two q11EdgeS001G039082P01AtanDown
  have hBridge8 : (q11EdgeS001G039082P01AtanDown ^ 2) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P01AtanDown ^ 2)) = N3.frac (-5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P01AtanH3 = N3.frac (144156664790532580177780647872582162536093871469199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6803c843c727088a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P01AtanH4 = N3.frac (13246548183859820618030975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8b81fc7e08aa6dee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5737314655677811526329 : Int) * (13246548183859820618030975 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-75999615032401246340592938047122344263350040775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P01AtanDown ^ 2)) * q11EdgeS001G039082P01AtanH4) = N3.frac (-75999615032401246340592938047122344263350040775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-75999615032401246340592938047122344263350040775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144156664790532580177780647872582162536093871469199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082P01AtanDown ^ 2)) * q11EdgeS001G039082P01AtanH4)) = N3.frac (144156664790532580177780647872582162536093871469199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144156664790532580177780647872582162536093871469199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144156664790532580177780647872582162536093871469199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082P01AtanDown ^ 2)) * q11EdgeS001G039082P01AtanH4)) = q11EdgeS001G039082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P01AtanDown ^ 2) 3 2 q11EdgeS001G039082P01AtanH4 q11EdgeS001G039082P01AtanH3 q11EdgeS001G039082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6de53db6d2eceadf : q11EdgeS001G039082P01AtanH2 = N3.frac (1220289655163338559768719606426573210043865356847129082216345569896280302413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G039082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P01AtanH2_exact : hsum (-q11EdgeS001G039082P01AtanDown ^ 2) 2 4 = q11EdgeS001G039082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G039082P01AtanDown = N3.frac (75745063573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75745063573 : Int) * (75745063573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5737314655677811526329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P01AtanDown ^ 2) = (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) := pow_two q11EdgeS001G039082P01AtanDown
  have hBridge8 : (q11EdgeS001G039082P01AtanDown ^ 2) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P01AtanDown ^ 2)) = N3.frac (-5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P01AtanH2 = N3.frac (1220289655163338559768719606426573210043865356847129082216345569896280302413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6de53db6d2eceadf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P01AtanH3 = N3.frac (144156664790532580177780647872582162536093871469199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6803c843c727088a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5737314655677811526329 : Int) * (144156664790532580177780647872582162536093871469199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-827072145616356126501112317653864284916196737534971152385505519901040471 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P01AtanDown ^ 2)) * q11EdgeS001G039082P01AtanH3) = N3.frac (-827072145616356126501112317653864284916196737534971152385505519901040471) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-827072145616356126501112317653864284916196737534971152385505519901040471 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220289655163338559768719606426573210043865356847129082216345569896280302413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082P01AtanDown ^ 2)) * q11EdgeS001G039082P01AtanH3)) = N3.frac (1220289655163338559768719606426573210043865356847129082216345569896280302413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220289655163338559768719606426573210043865356847129082216345569896280302413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220289655163338559768719606426573210043865356847129082216345569896280302413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082P01AtanDown ^ 2)) * q11EdgeS001G039082P01AtanH3)) = q11EdgeS001G039082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P01AtanDown ^ 2) 2 3 q11EdgeS001G039082P01AtanH3 q11EdgeS001G039082P01AtanH2 q11EdgeS001G039082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_edf8717a0509af10 : q11EdgeS001G039082P01AtanH1 = N3.frac (2460063840765910500034832650632295465277046637672283217520188998901614781346693983408008037180013403) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G039082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P01AtanH1_exact : hsum (-q11EdgeS001G039082P01AtanDown ^ 2) 1 5 = q11EdgeS001G039082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G039082P01AtanDown = N3.frac (75745063573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75745063573 : Int) * (75745063573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5737314655677811526329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P01AtanDown ^ 2) = (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) := pow_two q11EdgeS001G039082P01AtanDown
  have hBridge8 : (q11EdgeS001G039082P01AtanDown ^ 2) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P01AtanDown ^ 2)) = N3.frac (-5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P01AtanH1 = N3.frac (2460063840765910500034832650632295465277046637672283217520188998901614781346693983408008037180013403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_edf8717a0509af10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P01AtanH2 = N3.frac (1220289655163338559768719606426573210043865356847129082216345569896280302413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6de53db6d2eceadf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5737314655677811526329 : Int) * (1220289655163338559768719606426573210043865356847129082216345569896280302413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7001185722740645131417419993537227089077085649650731768644058133049001929945851868513173231731877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P01AtanDown ^ 2)) * q11EdgeS001G039082P01AtanH2) = N3.frac (-7001185722740645131417419993537227089077085649650731768644058133049001929945851868513173231731877) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7001185722740645131417419993537227089077085649650731768644058133049001929945851868513173231731877 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2460063840765910500034832650632295465277046637672283217520188998901614781346693983408008037180013403 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082P01AtanDown ^ 2)) * q11EdgeS001G039082P01AtanH2)) = N3.frac (2460063840765910500034832650632295465277046637672283217520188998901614781346693983408008037180013403) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2460063840765910500034832650632295465277046637672283217520188998901614781346693983408008037180013403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2460063840765910500034832650632295465277046637672283217520188998901614781346693983408008037180013403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082P01AtanDown ^ 2)) * q11EdgeS001G039082P01AtanH2)) = q11EdgeS001G039082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P01AtanDown ^ 2) 1 4 q11EdgeS001G039082P01AtanH2 q11EdgeS001G039082P01AtanH1 q11EdgeS001G039082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9e0665a9e98765e7 : q11EdgeS001G039082P01AtanH0 = N3.frac (8933381667243608958794715383805070963236615367847563466164715569592210266480451673345466667512595047226433685654949957160253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G039082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P01AtanH0_exact : hsum (-q11EdgeS001G039082P01AtanDown ^ 2) 0 6 = q11EdgeS001G039082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G039082P01AtanDown = N3.frac (75745063573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75745063573 : Int) * (75745063573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5737314655677811526329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P01AtanDown ^ 2) = (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) := pow_two q11EdgeS001G039082P01AtanDown
  have hBridge8 : (q11EdgeS001G039082P01AtanDown ^ 2) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P01AtanDown ^ 2)) = N3.frac (-5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P01AtanH0 = N3.frac (8933381667243608958794715383805070963236615367847563466164715569592210266480451673345466667512595047226433685654949957160253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9e0665a9e98765e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P01AtanH1 = N3.frac (2460063840765910500034832650632295465277046637672283217520188998901614781346693983408008037180013403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_edf8717a0509af10
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5737314655677811526329 : Int) * (2460063840765910500034832650632295465277046637672283217520188998901614781346693983408008037180013403 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-14114160327529304363044547185365181315815204305696005793519100821133743807903066046254481603082538698970805230620107387587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P01AtanDown ^ 2)) * q11EdgeS001G039082P01AtanH1) = N3.frac (-14114160327529304363044547185365181315815204305696005793519100821133743807903066046254481603082538698970805230620107387587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-14114160327529304363044547185365181315815204305696005793519100821133743807903066046254481603082538698970805230620107387587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8933381667243608958794715383805070963236615367847563466164715569592210266480451673345466667512595047226433685654949957160253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082P01AtanDown ^ 2)) * q11EdgeS001G039082P01AtanH1)) = N3.frac (8933381667243608958794715383805070963236615367847563466164715569592210266480451673345466667512595047226433685654949957160253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8933381667243608958794715383805070963236615367847563466164715569592210266480451673345466667512595047226433685654949957160253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8933381667243608958794715383805070963236615367847563466164715569592210266480451673345466667512595047226433685654949957160253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082P01AtanDown ^ 2)) * q11EdgeS001G039082P01AtanH1)) = q11EdgeS001G039082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P01AtanDown ^ 2) 0 5 q11EdgeS001G039082P01AtanH1 q11EdgeS001G039082P01AtanH0 q11EdgeS001G039082P01AtanH1_exact hBridge33
theorem q11EdgeS001G039082P01AtanP0_exact : (q11EdgeS001G039082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G039082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G039082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2e41d97b528eff7f : q11EdgeS001G039082P01AtanP1 = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G039082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P01AtanP1_exact : (q11EdgeS001G039082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G039082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G039082P01AtanP1 = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2e41d97b528eff7f
  have hBridge2 : q11EdgeS001G039082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082P01AtanDown = N3.frac (75745063573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75745063573 : Int) * (75745063573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5737314655677811526329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P01AtanDown ^ 2) = (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) := pow_two q11EdgeS001G039082P01AtanDown
  have hBridge10 : (q11EdgeS001G039082P01AtanDown ^ 2) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5737314655677811526329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5737314655677811526329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P01AtanP0 * (q11EdgeS001G039082P01AtanDown ^ 2)) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5737314655677811526329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5737314655677811526329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P01AtanP0 * (q11EdgeS001G039082P01AtanDown ^ 2)) = q11EdgeS001G039082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P01AtanDown ^ 2) 0 q11EdgeS001G039082P01AtanP0 q11EdgeS001G039082P01AtanP1 q11EdgeS001G039082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5c739404fd1ff723 : q11EdgeS001G039082P01AtanP2 = N3.frac (32916779458255405032130008568214448660216241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G039082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P01AtanP2_exact : (q11EdgeS001G039082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G039082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G039082P01AtanP2 = N3.frac (32916779458255405032130008568214448660216241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5c739404fd1ff723
  have hBridge2 : q11EdgeS001G039082P01AtanP1 = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2e41d97b528eff7f
  have hBridge3 : q11EdgeS001G039082P01AtanDown = N3.frac (75745063573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75745063573 : Int) * (75745063573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5737314655677811526329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P01AtanDown ^ 2) = (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) := pow_two q11EdgeS001G039082P01AtanDown
  have hBridge10 : (q11EdgeS001G039082P01AtanDown ^ 2) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5737314655677811526329 : Int) * (5737314655677811526329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (32916779458255405032130008568214448660216241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P01AtanP1 * (q11EdgeS001G039082P01AtanDown ^ 2)) = N3.frac (32916779458255405032130008568214448660216241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32916779458255405032130008568214448660216241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (32916779458255405032130008568214448660216241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P01AtanP1 * (q11EdgeS001G039082P01AtanDown ^ 2)) = q11EdgeS001G039082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P01AtanDown ^ 2) 1 q11EdgeS001G039082P01AtanP1 q11EdgeS001G039082P01AtanP2 q11EdgeS001G039082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c82b1c9d6d229e46 : q11EdgeS001G039082P01AtanP3 = N3.frac (188853921203563068550235413848034471874589038318884234411404909289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G039082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P01AtanP3_exact : (q11EdgeS001G039082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G039082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G039082P01AtanP3 = N3.frac (188853921203563068550235413848034471874589038318884234411404909289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c82b1c9d6d229e46
  have hBridge2 : q11EdgeS001G039082P01AtanP2 = N3.frac (32916779458255405032130008568214448660216241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5c739404fd1ff723
  have hBridge3 : q11EdgeS001G039082P01AtanDown = N3.frac (75745063573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75745063573 : Int) * (75745063573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5737314655677811526329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P01AtanDown ^ 2) = (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) := pow_two q11EdgeS001G039082P01AtanDown
  have hBridge10 : (q11EdgeS001G039082P01AtanDown ^ 2) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32916779458255405032130008568214448660216241 : Int) * (5737314655677811526329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (188853921203563068550235413848034471874589038318884234411404909289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P01AtanP2 * (q11EdgeS001G039082P01AtanDown ^ 2)) = N3.frac (188853921203563068550235413848034471874589038318884234411404909289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (188853921203563068550235413848034471874589038318884234411404909289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (188853921203563068550235413848034471874589038318884234411404909289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P01AtanP2 * (q11EdgeS001G039082P01AtanDown ^ 2)) = q11EdgeS001G039082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P01AtanDown ^ 2) 2 q11EdgeS001G039082P01AtanP2 q11EdgeS001G039082P01AtanP3 q11EdgeS001G039082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7ffdf682b7190f88 : q11EdgeS001G039082P01AtanP4 = N3.frac (1083514369903424995994239023777568041503870240287213699269543876353374316785420880170081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G039082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P01AtanP4_exact : (q11EdgeS001G039082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G039082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G039082P01AtanP4 = N3.frac (1083514369903424995994239023777568041503870240287213699269543876353374316785420880170081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7ffdf682b7190f88
  have hBridge2 : q11EdgeS001G039082P01AtanP3 = N3.frac (188853921203563068550235413848034471874589038318884234411404909289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c82b1c9d6d229e46
  have hBridge3 : q11EdgeS001G039082P01AtanDown = N3.frac (75745063573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75745063573 : Int) * (75745063573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5737314655677811526329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P01AtanDown ^ 2) = (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) := pow_two q11EdgeS001G039082P01AtanDown
  have hBridge10 : (q11EdgeS001G039082P01AtanDown ^ 2) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (188853921203563068550235413848034471874589038318884234411404909289 : Int) * (5737314655677811526329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1083514369903424995994239023777568041503870240287213699269543876353374316785420880170081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P01AtanP3 * (q11EdgeS001G039082P01AtanDown ^ 2)) = N3.frac (1083514369903424995994239023777568041503870240287213699269543876353374316785420880170081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1083514369903424995994239023777568041503870240287213699269543876353374316785420880170081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1083514369903424995994239023777568041503870240287213699269543876353374316785420880170081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P01AtanP3 * (q11EdgeS001G039082P01AtanDown ^ 2)) = q11EdgeS001G039082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P01AtanDown ^ 2) 3 q11EdgeS001G039082P01AtanP3 q11EdgeS001G039082P01AtanP4 q11EdgeS001G039082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_08cf5c2c86d9020d : q11EdgeS001G039082P01AtanP5 = N3.frac (6216462874084429693074709043551560448377331286421592074065753181812210353608323602372598305399804211729562649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G039082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P01AtanP5_exact : (q11EdgeS001G039082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G039082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G039082P01AtanP5 = N3.frac (6216462874084429693074709043551560448377331286421592074065753181812210353608323602372598305399804211729562649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_08cf5c2c86d9020d
  have hBridge2 : q11EdgeS001G039082P01AtanP4 = N3.frac (1083514369903424995994239023777568041503870240287213699269543876353374316785420880170081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7ffdf682b7190f88
  have hBridge3 : q11EdgeS001G039082P01AtanDown = N3.frac (75745063573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75745063573 : Int) * (75745063573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5737314655677811526329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P01AtanDown ^ 2) = (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) := pow_two q11EdgeS001G039082P01AtanDown
  have hBridge10 : (q11EdgeS001G039082P01AtanDown ^ 2) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1083514369903424995994239023777568041503870240287213699269543876353374316785420880170081 : Int) * (5737314655677811526329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6216462874084429693074709043551560448377331286421592074065753181812210353608323602372598305399804211729562649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P01AtanP4 * (q11EdgeS001G039082P01AtanDown ^ 2)) = N3.frac (6216462874084429693074709043551560448377331286421592074065753181812210353608323602372598305399804211729562649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6216462874084429693074709043551560448377331286421592074065753181812210353608323602372598305399804211729562649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6216462874084429693074709043551560448377331286421592074065753181812210353608323602372598305399804211729562649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P01AtanP4 * (q11EdgeS001G039082P01AtanDown ^ 2)) = q11EdgeS001G039082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P01AtanDown ^ 2) 4 q11EdgeS001G039082P01AtanP4 q11EdgeS001G039082P01AtanP5 q11EdgeS001G039082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_46fdb63b7496852f : q11EdgeS001G039082P01AtanP6 = N3.frac (35665803553961608374445409634105858546430896681900949245542395559928790900570889675903175661561588881235382858178498639090318485521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G039082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P01AtanP6_exact : (q11EdgeS001G039082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G039082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G039082P01AtanP6 = N3.frac (35665803553961608374445409634105858546430896681900949245542395559928790900570889675903175661561588881235382858178498639090318485521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_46fdb63b7496852f
  have hBridge2 : q11EdgeS001G039082P01AtanP5 = N3.frac (6216462874084429693074709043551560448377331286421592074065753181812210353608323602372598305399804211729562649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_08cf5c2c86d9020d
  have hBridge3 : q11EdgeS001G039082P01AtanDown = N3.frac (75745063573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75745063573 : Int) * (75745063573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5737314655677811526329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P01AtanDown ^ 2) = (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanDown) := pow_two q11EdgeS001G039082P01AtanDown
  have hBridge10 : (q11EdgeS001G039082P01AtanDown ^ 2) = N3.frac (5737314655677811526329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6216462874084429693074709043551560448377331286421592074065753181812210353608323602372598305399804211729562649 : Int) * (5737314655677811526329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (35665803553961608374445409634105858546430896681900949245542395559928790900570889675903175661561588881235382858178498639090318485521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P01AtanP5 * (q11EdgeS001G039082P01AtanDown ^ 2)) = N3.frac (35665803553961608374445409634105858546430896681900949245542395559928790900570889675903175661561588881235382858178498639090318485521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35665803553961608374445409634105858546430896681900949245542395559928790900570889675903175661561588881235382858178498639090318485521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (35665803553961608374445409634105858546430896681900949245542395559928790900570889675903175661561588881235382858178498639090318485521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P01AtanP5 * (q11EdgeS001G039082P01AtanDown ^ 2)) = q11EdgeS001G039082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P01AtanDown ^ 2) 5 q11EdgeS001G039082P01AtanP5 q11EdgeS001G039082P01AtanP6 q11EdgeS001G039082P01AtanP5_exact hBridge19
def q11EdgeS001G039082P01AtanSeries : QI := ⟨((10634405807510621560633883353712323265065330749239869319870436067224127041291630359431947501257309893366524927269656090509690542590759426707229929662589120506227 : Rat) / (45045 * 2 ^ 520)), ((10634405807651259445537171232047848215499781504370542478501514747050940278638065405295126792803735308354988198662904584585722396112104109931488532488420395357837 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G039082P01AtanShifted : QI := ⟨((10634405807510621560633883353712323265065330749239869319870436067224127041291630359431947501257309893366524927269656090509690542590759426707229929662589120506227 : Rat) / (45045 * 2 ^ 520)), ((10634405807651259445537171232047848215499781504370542478501514747050940278638065405295126792803735308354988198662904584585722396112104109931488532488420395357837 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G039082P01AtanPositive : QI := ⟨((4429439401912129990442203222032127996601726301548849024679868272069544253769411312018625051676747045256995166708227986882348684352625585685815885840874882532961872709856936807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4429439401914812445231867488710689841178807029295187421750005924706343135638953797487693793919308270330964340500632858730424792033669550479020460477323730597440813535527812249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G039082P01AtanValue : QI := ⟨((206435405761 : Rat) / 137438953472), ((825741623045 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8274201515ef65db : q11EdgeS001G039082P01AtanSeries.lo = N3.frac (10634405807510621560633883353712323265065330749239869319870436067224127041291630359431947501257309893366524927269656090509690542590759426707229929662589120506227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61b9fa30de5266fd : q11EdgeS001G039082P01AtanSeries.hi = N3.frac (10634405807651259445537171232047848215499781504370542478501514747050940278638065405295126792803735308354988198662904584585722396112104109931488532488420395357837) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P01AtanSeries_exact : atser q11EdgeS001G039082P01AtanRatio = q11EdgeS001G039082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G039082P01AtanRatio q11EdgeS001G039082P01AtanDown q11EdgeS001G039082P01AtanUp q11EdgeS001G039082P01AtanH0 q11EdgeS001G039082P01AtanP6 q11EdgeS001G039082P01AtanSeries
    q11EdgeS001G039082P01AtanDown_exact q11EdgeS001G039082P01AtanUp_exact q11EdgeS001G039082P01AtanH0_exact q11EdgeS001G039082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P01AtanDown = N3.frac (75745063573) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G039082P01AtanUp = N3.frac (37872531787) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G039082P01AtanH0 = N3.frac (8933381667243608958794715383805070963236615367847563466164715569592210266480451673345466667512595047226433685654949957160253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9e0665a9e98765e7
  have hBridge7 : q11EdgeS001G039082P01AtanP6 = N3.frac (35665803553961608374445409634105858546430896681900949245542395559928790900570889675903175661561588881235382858178498639090318485521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_46fdb63b7496852f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (75745063573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75745063573 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G039082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (75745063573 : Int) * (8933381667243608958794715383805070963236615367847563466164715569592210266480451673345466667512595047226433685654949957160253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (676659562307239892261858054202756194750133776878962474917798615308224872320145082959306602322093965630371156846002882647236990033763969 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanH0) = N3.frac (676659562307239892261858054202756194750133776878962474917798615308224872320145082959306602322093965630371156846002882647236990033763969) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (75745063573 : Int) * (35665803553961608374445409634105858546430896681900949245542395559928790900570889675903175661561588881235382858178498639090318485521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2701508557576951362323696741353374924611153641421982159092655138553519198116765960494455406677568882264064021369724822399590156574605225026533 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanP6) = N3.frac (2701508557576951362323696741353374924611153641421982159092655138553519198116765960494455406677568882264064021369724822399590156574605225026533) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2701508557576951362323696741353374924611153641421982159092655138553519198116765960494455406677568882264064021369724822399590156574605225026533 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2701508557576951362323696741353374924611153641421982159092655138553519198116765960494455406677568882264064021369724822399590156574605225026533 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanP6) / (13 : Rat)) = N3.frac (2701508557576951362323696741353374924611153641421982159092655138553519198116765960494455406677568882264064021369724822399590156574605225026533) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((676659562307239892261858054202756194750133776878962474917798615308224872320145082959306602322093965630371156846002882647236990033763969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2701508557576951362323696741353374924611153641421982159092655138553519198116765960494455406677568882264064021369724822399590156574605225026533 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10634405807510621560633883353712323265065330749239869319870436067224127041291630359431947501257309893366524927269656090509690542590759426707229929662589120506227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanH0) - ((q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanP6) / (13 : Rat))) = N3.frac (10634405807510621560633883353712323265065330749239869319870436067224127041291630359431947501257309893366524927269656090509690542590759426707229929662589120506227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((676659562307239892261858054202756194750133776878962474917798615308224872320145082959306602322093965630371156846002882647236990033763969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2701508557576951362323696741353374924611153641421982159092655138553519198116765960494455406677568882264064021369724822399590156574605225026533 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10634405807510640282088187361985264168283748328128096875165171121560489553391740535319990450445416119942493202822010180473358634783778655867014991676798554379917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanH0) + ((q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanP6) / (13 : Rat))) = N3.frac (10634405807510640282088187361985264168283748328128096875165171121560489553391740535319990450445416119942493202822010180473358634783778655867014991676798554379917) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((37872531787 : Int) * 1099511627776 - (75745063573 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G039082P01AtanUp - q11EdgeS001G039082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10634405807510640282088187361985264168283748328128096875165171121560489553391740535319990450445416119942493202822010180473358634783778655867014991676798554379917 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10634405807651259445537171232047848215499781504370542478501514747050940278638065405295126792803735308354988198662904584585722396112104109931488532488420395357837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanH0) + ((q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G039082P01AtanUp - q11EdgeS001G039082P01AtanDown)) = N3.frac (10634405807651259445537171232047848215499781504370542478501514747050940278638065405295126792803735308354988198662904584585722396112104109931488532488420395357837) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G039082P01AtanSeries.lo = N3.frac (10634405807510621560633883353712323265065330749239869319870436067224127041291630359431947501257309893366524927269656090509690542590759426707229929662589120506227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8274201515ef65db
  have hBridge52 : q11EdgeS001G039082P01AtanSeries.hi = N3.frac (10634405807651259445537171232047848215499781504370542478501514747050940278638065405295126792803735308354988198662904584585722396112104109931488532488420395357837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61b9fa30de5266fd
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10634405807510621560633883353712323265065330749239869319870436067224127041291630359431947501257309893366524927269656090509690542590759426707229929662589120506227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10634405807510621560633883353712323265065330749239869319870436067224127041291630359431947501257309893366524927269656090509690542590759426707229929662589120506227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanH0) - ((q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanP6) / (13 : Rat))) = q11EdgeS001G039082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10634405807651259445537171232047848215499781504370542478501514747050940278638065405295126792803735308354988198662904584585722396112104109931488532488420395357837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10634405807651259445537171232047848215499781504370542478501514747050940278638065405295126792803735308354988198662904584585722396112104109931488532488420395357837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanH0) + ((q11EdgeS001G039082P01AtanDown * q11EdgeS001G039082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G039082P01AtanUp - q11EdgeS001G039082P01AtanDown)) = q11EdgeS001G039082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ce0e874dd5c9fd19 : q11EdgeS001G039082P01AtanShifted.lo = N3.frac (10634405807510621560633883353712323265065330749239869319870436067224127041291630359431947501257309893366524927269656090509690542590759426707229929662589120506227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf7b1e758055f9f3 : q11EdgeS001G039082P01AtanShifted.hi = N3.frac (10634405807651259445537171232047848215499781504370542478501514747050940278638065405295126792803735308354988198662904584585722396112104109931488532488420395357837) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P01AtanShifted_exact : atanS q11EdgeS001G039082P01AtanReduced = q11EdgeS001G039082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G039082P01AtanReduced q11EdgeS001G039082P01AtanRatio q11EdgeS001G039082P01AtanIndex q11EdgeS001G039082P01AtanSeries q11EdgeS001G039082P01AtanShifted
    q11EdgeS001G039082P01AtanIndex_exact q11EdgeS001G039082P01AtanRatio_exact q11EdgeS001G039082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P01AtanSeries.lo = N3.frac (10634405807510621560633883353712323265065330749239869319870436067224127041291630359431947501257309893366524927269656090509690542590759426707229929662589120506227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8274201515ef65db
  have hBridge5 : q11EdgeS001G039082P01AtanSeries.hi = N3.frac (10634405807651259445537171232047848215499781504370542478501514747050940278638065405295126792803735308354988198662904584585722396112104109931488532488420395357837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61b9fa30de5266fd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10634405807510621560633883353712323265065330749239869319870436067224127041291630359431947501257309893366524927269656090509690542590759426707229929662589120506227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10634405807510621560633883353712323265065330749239869319870436067224127041291630359431947501257309893366524927269656090509690542590759426707229929662589120506227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G039082P01AtanSeries.lo) = N3.frac (10634405807510621560633883353712323265065330749239869319870436067224127041291630359431947501257309893366524927269656090509690542590759426707229929662589120506227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10634405807651259445537171232047848215499781504370542478501514747050940278638065405295126792803735308354988198662904584585722396112104109931488532488420395357837 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10634405807651259445537171232047848215499781504370542478501514747050940278638065405295126792803735308354988198662904584585722396112104109931488532488420395357837 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G039082P01AtanSeries.hi) = N3.frac (10634405807651259445537171232047848215499781504370542478501514747050940278638065405295126792803735308354988198662904584585722396112104109931488532488420395357837) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G039082P01AtanShifted.lo = N3.frac (10634405807510621560633883353712323265065330749239869319870436067224127041291630359431947501257309893366524927269656090509690542590759426707229929662589120506227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce0e874dd5c9fd19
  have hBridge17 : q11EdgeS001G039082P01AtanShifted.hi = N3.frac (10634405807651259445537171232047848215499781504370542478501514747050940278638065405295126792803735308354988198662904584585722396112104109931488532488420395357837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf7b1e758055f9f3
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (10634405807510621560633883353712323265065330749239869319870436067224127041291630359431947501257309893366524927269656090509690542590759426707229929662589120506227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10634405807510621560633883353712323265065330749239869319870436067224127041291630359431947501257309893366524927269656090509690542590759426707229929662589120506227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G039082P01AtanSeries.lo) = q11EdgeS001G039082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (10634405807651259445537171232047848215499781504370542478501514747050940278638065405295126792803735308354988198662904584585722396112104109931488532488420395357837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10634405807651259445537171232047848215499781504370542478501514747050940278638065405295126792803735308354988198662904584585722396112104109931488532488420395357837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G039082P01AtanSeries.hi) = q11EdgeS001G039082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G039082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7272aa8db9906465 : q11EdgeS001G039082P01AtanPositive.lo = N3.frac (4429439401912129990442203222032127996601726301548849024679868272069544253769411312018625051676747045256995166708227986882348684352625585685815885840874882532961872709856936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ba9984425a1be9e : q11EdgeS001G039082P01AtanPositive.hi = N3.frac (4429439401914812445231867488710689841178807029295187421750005924706343135638953797487693793919308270330964340500632858730424792033669550479020460477323730597440813535527812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P01AtanPositive_exact : atanP q11EdgeS001G039082P01AtanMagnitude = q11EdgeS001G039082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G039082P01AtanMagnitude q11EdgeS001G039082P01AtanReduced q11EdgeS001G039082P01AtanShifted q11EdgeS001G039082P01AtanPositive
    q11EdgeS001G039082P01AtanReduced_exact q11EdgeS001G039082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P01AtanMagnitude = N3.frac (5073606086924607494407) (349519373775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (349519373775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349519373774999999999 rfl
  have hInt7 : (1 : Int) * 349519373775000000000 < (5073606086924607494407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4724086713149607494406 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G039082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G039082P01AtanShifted.lo = N3.frac (10634405807510621560633883353712323265065330749239869319870436067224127041291630359431947501257309893366524927269656090509690542590759426707229929662589120506227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce0e874dd5c9fd19
  have hBridge24 : q11EdgeS001G039082P01AtanShifted.hi = N3.frac (10634405807651259445537171232047848215499781504370542478501514747050940278638065405295126792803735308354988198662904584585722396112104109931488532488420395357837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf7b1e758055f9f3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10634405807651259445537171232047848215499781504370542478501514747050940278638065405295126792803735308354988198662904584585722396112104109931488532488420395357837 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4429439401912129990442203222032127996601726301548849024679868272069544253769411312018625051676747045256995166708227986882348684352625585685815885840874882532961872709856936807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082P01AtanShifted.hi) = N3.frac (4429439401912129990442203222032127996601726301548849024679868272069544253769411312018625051676747045256995166708227986882348684352625585685815885840874882532961872709856936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10634405807510621560633883353712323265065330749239869319870436067224127041291630359431947501257309893366524927269656090509690542590759426707229929662589120506227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4429439401914812445231867488710689841178807029295187421750005924706343135638953797487693793919308270330964340500632858730424792033669550479020460477323730597440813535527812249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082P01AtanShifted.lo) = N3.frac (4429439401914812445231867488710689841178807029295187421750005924706343135638953797487693793919308270330964340500632858730424792033669550479020460477323730597440813535527812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G039082P01AtanPositive.lo = N3.frac (4429439401912129990442203222032127996601726301548849024679868272069544253769411312018625051676747045256995166708227986882348684352625585685815885840874882532961872709856936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7272aa8db9906465
  have hBridge46 : q11EdgeS001G039082P01AtanPositive.hi = N3.frac (4429439401914812445231867488710689841178807029295187421750005924706343135638953797487693793919308270330964340500632858730424792033669550479020460477323730597440813535527812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ba9984425a1be9e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4429439401912129990442203222032127996601726301548849024679868272069544253769411312018625051676747045256995166708227986882348684352625585685815885840874882532961872709856936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4429439401912129990442203222032127996601726301548849024679868272069544253769411312018625051676747045256995166708227986882348684352625585685815885840874882532961872709856936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082P01AtanShifted.hi) = q11EdgeS001G039082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4429439401914812445231867488710689841178807029295187421750005924706343135638953797487693793919308270330964340500632858730424792033669550479020460477323730597440813535527812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4429439401914812445231867488710689841178807029295187421750005924706343135638953797487693793919308270330964340500632858730424792033669550479020460477323730597440813535527812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082P01AtanShifted.lo) = q11EdgeS001G039082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G039082P01AtanValue_exact : atanI q11EdgeS001G039082P01AtanArgument = q11EdgeS001G039082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G039082P01AtanArgument q11EdgeS001G039082P01AtanMagnitude q11EdgeS001G039082P01AtanPositive q11EdgeS001G039082P01AtanValue
    q11EdgeS001G039082P01AtanMagnitude_exact q11EdgeS001G039082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P01AtanArgument = N3.frac (5073606086924607494407) (349519373775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (349519373775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349519373774999999999 rfl
  have hInt7 : (0 : Int) * 349519373775000000000 ≤ (5073606086924607494407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5073606086924607494407 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G039082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082P01AtanPositive.lo = N3.frac (4429439401912129990442203222032127996601726301548849024679868272069544253769411312018625051676747045256995166708227986882348684352625585685815885840874882532961872709856936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7272aa8db9906465
  have hBridge10 : q11EdgeS001G039082P01AtanPositive.hi = N3.frac (4429439401914812445231867488710689841178807029295187421750005924706343135638953797487693793919308270330964340500632858730424792033669550479020460477323730597440813535527812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ba9984425a1be9e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1651483246088 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4429439401912129990442203222032127996601726301548849024679868272069544253769411312018625051676747045256995166708227986882348684352625585685815885840874882532961872709856936807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1337088053861747840650376824121362910562374231727441427359326289957062280810543935964823494194071141694992558264503919677588393219742476590448261824594458560112748749737951232 rfl
  have hInt13 : (4429439401912129990442203222032127996601726301548849024679868272069544253769411312018625051676747045256995166708227986882348684352625585685815885840874882532961872709856936807 : Int) * 1099511627776 < ((1651483246088 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1611909544791886370044505773750621165669598587552755641486170903560744656370427370529514531982335913482241255466014948294615433202445674011295408680674379839887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G039082P01AtanPositive.lo) = N3.frac (1651483246088) 1099511627776 := root129_rdn_cert (1651483246088 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1651483246090 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4429439401914812445231867488710689841178807029295187421750005924706343135638953797487693793919308270330964340500632858730424792033669550479020460477323730597440813535527812249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1337480687427399186242384919880528100865620398764924049588226218756647618114172311429950676438216368250678495844823582024290915594751407880260946854672852665878453218101428223 rfl
  have hInt17 : (4429439401914812445231867488710689841178807029295187421750005924706343135638953797487693793919308270330964340500632858730424792033669550479020460477323730597440813535527812249 : Int) * 1099511627776 ≤ (1651483246090 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1611516911226235024452497677991455975366352420515273019257270974761159319066798995064387349738190686926555317885695285947912910827436742721482723650595985734121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G039082P01AtanPositive.hi) = N3.frac (1651483246090) 1099511627776 := root129_rup_cert (1651483246090 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G039082P01AtanValue.lo = N3.frac (206435405761) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G039082P01AtanValue.hi = N3.frac (825741623045) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1651483246088 : Int) * 137438953472 = (206435405761 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G039082P01AtanPositive.lo) = q11EdgeS001G039082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1651483246090 : Int) * 549755813888 = (825741623045 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G039082P01AtanPositive.hi) = q11EdgeS001G039082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G039082P01 : EV := ⟨⟨((-422654309877 : Rat) / 1099511627776), ((-211327154937 : Rat) / 549755813888)⟩, ⟨((388351921911 : Rat) / 549755813888), ((776703843823 : Rat) / 1099511627776)⟩, ⟨((206435405761 : Rat) / 137438953472), ((825741623045 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G039082P01AtU_exact : edge q11EdgeS001G039082P01U q11EdgeS001G039082Y = q11EdgeS001G039082P01 := by
  refine q11Edge082_exact q11EdgeS001G039082P01U q11EdgeS001G039082Y q11EdgeS001G039082P01LogArgument q11EdgeS001G039082P01AtanArgument q11EdgeS001G039082P01LogValue q11EdgeS001G039082P01AtanValue q11EdgeS001G039082P01
    q11EdgeS001G039082P01LogArgument_exact q11EdgeS001G039082P01AtanArgument_exact q11EdgeS001G039082P01LogValue_exact q11EdgeS001G039082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P01U = N3.frac (5073606086924607494407) (2509318189404783902500) := rfl
  have hBridge5 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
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
  have hInt17 : 0 < (2509318189404783902500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2509318189404783902499 rfl
  have hInt18 : (0 : Int) * 2509318189404783902500 ≤ (5073606086924607494407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5073606086924607494407 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G039082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003727275761913561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003727275761913560 rfl
  have hInt22 : (0 : Int) * 1003727275761913561 ≤ (139807749510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139807749510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G039082P01LogValue.lo = N3.frac (388351921911) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G039082P01LogValue.hi = N3.frac (776703843823) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (388351921911 : Int) * (549755813888 : Int) = (388351921911 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P01LogValue.lo) = N3.frac (388351921911) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (776703843823 : Int) * (1099511627776 : Int) = (776703843823 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P01LogValue.hi) = N3.frac (776703843823) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G039082P01AtanValue.lo = N3.frac (206435405761) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G039082P01AtanValue.hi = N3.frac (825741623045) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((388351921911 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-161403891977 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P01LogValue.lo) - (1 : Rat)) = N3.frac (-161403891977) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2509318189404783902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1379512263520189512599648337920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5073606086924607494407 : Int) * (-161403891977 : Int) * (1379512263520189512599648337920000 : Int) = (-818899768787829020170392059672639 : Int) * 2509318189404783902500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P01LogValue.lo) - (1 : Rat))) = N3.frac (-818899768787829020170392059672639) (1379512263520189512599648337920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077743955875148056718475264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (139807749510000000 : Int) * (206435405761 : Int) * (1077743955875148056718475264 : Int) = (225478667958039835368046875 : Int) * 1003727275761913561 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G039082Y * q11EdgeS001G039082P01AtanValue.lo) = N3.frac (225478667958039835368046875) (1077743955875148056718475264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1379512263520189512599648337920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077743955875148056718475264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1379512263520189512599648337920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-818899768787829020170392059672639 : Int) * 1077743955875148056718475264 + (225478667958039835368046875 : Int) * 1379512263520189512599648337920000) * (1379512263520189512599648337920000 : Int) = (-530287073801538030899292059672639 : Int) * 1379512263520189512599648337920000 * 1077743955875148056718475264 := rfl
  have hBridge57 : ((q11EdgeS001G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P01AtanValue.lo)) = N3.frac (-530287073801538030899292059672639) (1379512263520189512599648337920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((776703843823 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-322807783953 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P01LogValue.hi) - (1 : Rat)) = N3.frac (-322807783953) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2509318189404783902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2759024527040379025199296675840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5073606086924607494407 : Int) * (-322807783953 : Int) * (2759024527040379025199296675840000 : Int) = (-1637799537570584434253859511850871 : Int) * 2509318189404783902500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1637799537570584434253859511850871) (2759024527040379025199296675840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4310975823500592226873901056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (139807749510000000 : Int) * (825741623045 : Int) * (4310975823500592226873901056 : Int) = (901914671833251589515234375 : Int) * 1003727275761913561 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G039082Y * q11EdgeS001G039082P01AtanValue.hi) = N3.frac (901914671833251589515234375) (4310975823500592226873901056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2759024527040379025199296675840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4310975823500592226873901056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2759024527040379025199296675840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1637799537570584434253859511850871 : Int) * 4310975823500592226873901056 + (901914671833251589515234375 : Int) * 2759024527040379025199296675840000) * (2759024527040379025199296675840000 : Int) = (-1060574147597303416964109511850871 : Int) * 2759024527040379025199296675840000 * 4310975823500592226873901056 := rfl
  have hBridge77 : ((q11EdgeS001G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P01AtanValue.hi)) = N3.frac (-1060574147597303416964109511850871) (2759024527040379025199296675840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1379512263520189512599648337920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-422654309877 : Int) * 1379512263520189512599648337920000 ≤ (-530287073801538030899292059672639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 882936377606966799772657056219136 rfl
  have hInt80 : (-530287073801538030899292059672639 : Int) * 1099511627776 < ((-422654309877 : Int)+1) * 1379512263520189512599648337920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 496575885913222712826991281700863 rfl
  have hBridge81 : (rdn ((q11EdgeS001G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P01AtanValue.lo))) = N3.frac (-422654309877) 1099511627776 := root129_rdn_cert (-422654309877 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2759024527040379025199296675840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-422654309874 : Int)-1) * 2759024527040379025199296675840000 < (-1060574147597303416964109511850871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2594913819659069317060850146607103 rfl
  have hInt84 : (-1060574147597303416964109511850871 : Int) * 1099511627776 ≤ (-422654309874 : Int) * 2759024527040379025199296675840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164110707381309708138446529232896 rfl
  have hBridge85 : (rup ((q11EdgeS001G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P01AtanValue.hi))) = N3.frac (-422654309874) 1099511627776 := root129_rup_cert (-422654309874 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G039082P01.g.lo = N3.frac (-422654309877) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-422654309877 : Int) * 1099511627776 = (-422654309877 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P01AtanValue.lo))) = q11EdgeS001G039082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G039082P01.g.hi = N3.frac (-211327154937) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-422654309874 : Int) * 549755813888 = (-211327154937 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P01AtanValue.hi))) = q11EdgeS001G039082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G039082P01.l.lo = N3.frac (388351921911) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (388351921911 : Int) * 549755813888 = (388351921911 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P01LogValue.lo) = q11EdgeS001G039082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G039082P01.l.hi = N3.frac (776703843823) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (776703843823 : Int) * 1099511627776 = (776703843823 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P01LogValue.hi) = q11EdgeS001G039082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G039082P01.a.lo = N3.frac (206435405761) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (206435405761 : Int) * 137438953472 = (206435405761 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G039082P01AtanValue.lo = q11EdgeS001G039082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G039082P01.a.hi = N3.frac (825741623045) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (825741623045 : Int) * 549755813888 = (825741623045 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G039082P01AtanValue.hi = q11EdgeS001G039082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G039082P01_exact : edge (q11EdgeS001G039082X - pinnedEdge 1) q11EdgeS001G039082Y = q11EdgeS001G039082P01 := by
  rw [q11EdgeS001G039082P01U_exact]
  exact q11EdgeS001G039082P01AtU_exact

end Li2Lean.P0.Q11Data
end
