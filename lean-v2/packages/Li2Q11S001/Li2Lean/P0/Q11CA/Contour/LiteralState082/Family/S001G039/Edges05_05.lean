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
def q11EdgeS001G039082P05U : Rat := ((3818946992222215543157 : Rat) / 2509318189404783902500)
def q11EdgeS001G039082P05LogArgument : Rat := ((14706519922047174982030147415108560529526649 : Rat) / 6296677775677702939479155152723129506250000)
def q11EdgeS001G039082P05AtanArgument : Rat := ((293765153247862734089 : Rat) / 26886105675000000000)
theorem q11EdgeS001G039082P05U_exact : q11EdgeS001G039082X - pinnedEdge 5 = q11EdgeS001G039082P05U := by
  have hBridge1 : q11EdgeS001G039082X = N3.frac (12029200815902802915689) (5018636378809567805000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2509318189404783902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029200815902802915689 : Int) * 32 - (28 : Int) * 5018636378809567805000) * (2509318189404783902500 : Int) = (3818946992222215543157 : Int) * 5018636378809567805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G039082X - pinnedEdge 5) = N3.frac (3818946992222215543157) (2509318189404783902500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G039082P05U = N3.frac (3818946992222215543157) (2509318189404783902500) := rfl
  have hInt9 : (2509318189404783902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2509318189404783902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3818946992222215543157 : Int) * 2509318189404783902500 = (3818946992222215543157 : Int) * 2509318189404783902500 := rfl
  have hBridge12 : (q11EdgeS001G039082X - pinnedEdge 5) = q11EdgeS001G039082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G039082P05LogArgument_exact : q11EdgeS001G039082P05U ^ 2 + q11EdgeS001G039082Y ^ 2 = q11EdgeS001G039082P05LogArgument := by
  have hBridge1 : q11EdgeS001G039082P05U = N3.frac (3818946992222215543157) (2509318189404783902500) := rfl
  have hInt2 : (2509318189404783902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2509318189404783902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6296677775677702939479155152723129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3818946992222215543157 : Int) * (3818946992222215543157 : Int) * (6296677775677702939479155152723129506250000 : Int) = (14584356129403106824279522415108560529526649 : Int) * 2509318189404783902500 * 2509318189404783902500 := rfl
  have hBridge6 : (q11EdgeS001G039082P05U * q11EdgeS001G039082P05U) = N3.frac (14584356129403106824279522415108560529526649) (6296677775677702939479155152723129506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P05U ^ 2) = (q11EdgeS001G039082P05U * q11EdgeS001G039082P05U) := pow_two q11EdgeS001G039082P05U
  have hBridge8 : (q11EdgeS001G039082P05U ^ 2) = N3.frac (14584356129403106824279522415108560529526649) (6296677775677702939479155152723129506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14584356129403106824279522415108560529526649 : Int) * 1007468444108432470316664824435700721 + (19546206823050905240100000000000000 : Int) * 6296677775677702939479155152723129506250000) * (6296677775677702939479155152723129506250000 : Int) = (14706519922047174982030147415108560529526649 : Int) * 6296677775677702939479155152723129506250000 * 1007468444108432470316664824435700721 := rfl
  have hBridge21 : ((q11EdgeS001G039082P05U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = N3.frac (14706519922047174982030147415108560529526649) (6296677775677702939479155152723129506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G039082P05LogArgument = N3.frac (14706519922047174982030147415108560529526649) (6296677775677702939479155152723129506250000) := rfl
  have hInt23 : (6296677775677702939479155152723129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6296677775677702939479155152723129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14706519922047174982030147415108560529526649 : Int) * 6296677775677702939479155152723129506250000 = (14706519922047174982030147415108560529526649 : Int) * 6296677775677702939479155152723129506250000 := rfl
  have hBridge26 : ((q11EdgeS001G039082P05U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = q11EdgeS001G039082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G039082P05AtanArgument_exact : q11EdgeS001G039082P05U / q11EdgeS001G039082Y = q11EdgeS001G039082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G039082P05U = N3.frac (3818946992222215543157) (2509318189404783902500) := rfl
  have hBridge2 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt3 : (2509318189404783902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26886105675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (139807749510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3818946992222215543157 : Int) * 1003727275761913561 * (26886105675000000000 : Int) = (293765153247862734089 : Int) * 2509318189404783902500 * (139807749510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G039082P05U / q11EdgeS001G039082Y) = N3.frac (293765153247862734089) (26886105675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G039082P05AtanArgument = N3.frac (293765153247862734089) (26886105675000000000) := rfl
  have hInt10 : (26886105675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26886105675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (293765153247862734089 : Int) * 26886105675000000000 = (293765153247862734089 : Int) * 26886105675000000000 := rfl
  have hBridge13 : (q11EdgeS001G039082P05U / q11EdgeS001G039082Y) = q11EdgeS001G039082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G039082P05LogK : Int := 1
def q11EdgeS001G039082P05LogDown : Rat := ((1284009618601 : Rat) / 1099511627776)
def q11EdgeS001G039082P05LogUp : Rat := ((642004809301 : Rat) / 549755813888)
def q11EdgeS001G039082P05LogY : Rat := ((184497990825 : Rat) / 2383521246377)
theorem q11EdgeS001G039082P05LogK_exact : logRed q11EdgeS001G039082P05LogArgument = q11EdgeS001G039082P05LogK := by
  have hBridge1 : q11EdgeS001G039082P05LogArgument = N3.frac (14706519922047174982030147415108560529526649) (6296677775677702939479155152723129506250000) := rfl
  have hInt2 : (6296677775677702939479155152723129506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2979632394129666552066766880038278505625849 : Int) * 14706519922047174982030147415108560529526649 + (-6959229092825664100481886685236601111544155 : Int) * 6296677775677702939479155152723129506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G039082P05LogArgument.num = (14706519922047174982030147415108560529526649 : Int) ∧ q11EdgeS001G039082P05LogArgument.den = (6296677775677702939479155152723129506250000 : Nat) := N3.canonical hInt2 (2979632394129666552066766880038278505625849) (-6959229092825664100481886685236601111544155) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14706519922047174982030147415108560529526649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14706519922047174982030147415108560529526649 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14706519922047174982030147415108560529526649 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6296677775677702939479155152723129506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6296677775677702939479155152723129506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6296677775677702939479155152723129506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6296677775677702939479155152723129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12593355551355405878958310305446259012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14706519922047174982030147415108560529526649 : Int) * 1 * (12593355551355405878958310305446259012500000 : Int) = (14706519922047174982030147415108560529526649 : Int) * 6296677775677702939479155152723129506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G039082P05LogArgument / pow2z (1 : Int)) = N3.frac (14706519922047174982030147415108560529526649) (12593355551355405878958310305446259012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12593355551355405878958310305446259012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12593355551355405878958310305446259012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14706519922047174982030147415108560529526649 : Int) * 3 ≤ (4 : Int) * 12593355551355405878958310305446259012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6253862439280098569742798976459354461420053 rfl
  have hBridge42 : (q11EdgeS001G039082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12593355551355405878958310305446259012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12593355551355405878958310305446259012499999 rfl
  have hInt45 : (2 : Int) * 12593355551355405878958310305446259012500000 ≤ (14706519922047174982030147415108560529526649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18932848663430713188173821634433163563579947 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G039082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G039082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G039082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14706519922047174982030147415108560529526649 : Int) - (Nat.log2 6296677775677702939479155152723129506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G039082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G039082P05LogDown_exact : rdn (q11EdgeS001G039082P05LogArgument / pow2z q11EdgeS001G039082P05LogK) = q11EdgeS001G039082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G039082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G039082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P05LogArgument = N3.frac (14706519922047174982030147415108560529526649) (6296677775677702939479155152723129506250000) := rfl
  have hInt10 : (6296677775677702939479155152723129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12593355551355405878958310305446259012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14706519922047174982030147415108560529526649 : Int) * 1 * (12593355551355405878958310305446259012500000 : Int) = (14706519922047174982030147415108560529526649 : Int) * 6296677775677702939479155152723129506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P05LogArgument / pow2z q11EdgeS001G039082P05LogK) = N3.frac (14706519922047174982030147415108560529526649) (12593355551355405878958310305446259012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12593355551355405878958310305446259012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1284009618601 : Int) * 12593355551355405878958310305446259012500000 ≤ (14706519922047174982030147415108560529526649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7621223513457747015793315829686461248102624 rfl
  have hInt18 : (14706519922047174982030147415108560529526649 : Int) * 1099511627776 < ((1284009618601 : Int)+1) * 12593355551355405878958310305446259012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4972132037897658863164994475759797764397375 rfl
  have hBridge19 : (rdn (q11EdgeS001G039082P05LogArgument / pow2z q11EdgeS001G039082P05LogK)) = N3.frac (1284009618601) 1099511627776 := root129_rdn_cert (1284009618601 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082P05LogDown = N3.frac (1284009618601) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1284009618601 : Int) * 1099511627776 = (1284009618601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G039082P05LogArgument / pow2z q11EdgeS001G039082P05LogK)) = q11EdgeS001G039082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082P05LogUp_exact : rup (q11EdgeS001G039082P05LogArgument / pow2z q11EdgeS001G039082P05LogK) = q11EdgeS001G039082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G039082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G039082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P05LogArgument = N3.frac (14706519922047174982030147415108560529526649) (6296677775677702939479155152723129506250000) := rfl
  have hInt10 : (6296677775677702939479155152723129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12593355551355405878958310305446259012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14706519922047174982030147415108560529526649 : Int) * 1 * (12593355551355405878958310305446259012500000 : Int) = (14706519922047174982030147415108560529526649 : Int) * 6296677775677702939479155152723129506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P05LogArgument / pow2z q11EdgeS001G039082P05LogK) = N3.frac (14706519922047174982030147415108560529526649) (12593355551355405878958310305446259012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12593355551355405878958310305446259012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1284009618602 : Int)-1) * 12593355551355405878958310305446259012500000 < (14706519922047174982030147415108560529526649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7621223513457747015793315829686461248102623 rfl
  have hInt18 : (14706519922047174982030147415108560529526649 : Int) * 1099511627776 ≤ (1284009618602 : Int) * 12593355551355405878958310305446259012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4972132037897658863164994475759797764397376 rfl
  have hBridge19 : (rup (q11EdgeS001G039082P05LogArgument / pow2z q11EdgeS001G039082P05LogK)) = N3.frac (1284009618602) 1099511627776 := root129_rup_cert (1284009618602 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082P05LogUp = N3.frac (642004809301) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1284009618602 : Int) * 549755813888 = (642004809301 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G039082P05LogArgument / pow2z q11EdgeS001G039082P05LogK)) = q11EdgeS001G039082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082P05LogY_exact : logCoordinate q11EdgeS001G039082P05LogDown = q11EdgeS001G039082P05LogY := by
  have hBridge1 : q11EdgeS001G039082P05LogDown = N3.frac (1284009618601) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1284009618601 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (184497990825 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G039082P05LogDown - (1 : Rat)) = N3.frac (184497990825) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1284009618601 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2383521246377 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G039082P05LogDown + (1 : Rat)) = N3.frac (2383521246377) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (184497990825 : Int) * 1099511627776 * (2383521246377 : Int) = (184497990825 : Int) * 1099511627776 * (2383521246377 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G039082P05LogDown - (1 : Rat)) / (q11EdgeS001G039082P05LogDown + (1 : Rat))) = N3.frac (184497990825) (2383521246377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G039082P05LogDown = ((q11EdgeS001G039082P05LogDown - (1 : Rat)) / (q11EdgeS001G039082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G039082P05LogDown = N3.frac (184497990825) (2383521246377) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G039082P05LogY = N3.frac (184497990825) (2383521246377) := rfl
  have hInt23 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (184497990825 : Int) * 2383521246377 = (184497990825 : Int) * 2383521246377 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G039082P05LogDown = q11EdgeS001G039082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G039082P05LogH0 : Rat := ((456615488202736026082840447544582364406133169242503695373983154972158155690996496004293255359256625578735222404759206413056348 : Rat) / 455702068990283604584680307223106379160017714330817070613608318111888203547782197278296637409971378854264531635231057479786973)
def q11EdgeS001G039082P05LogH1 : Rat := ((80502267763966751299435083616029975507484805805039884948000543843917004682651984341637511035192545837 : Rat) / 240637994823981888317481656222961442134938023855914879781014814340326860771220288434564406631843321511)
def q11EdgeS001G039082P05LogH2 : Rat := ((14179739680612644399108423577406514382858627790855903549151181069919949112928 : Rat) / 70595154760278510024044278936053790874486589233136128709109645394432313705265)
def q11EdgeS001G039082P05LogH3 : Rat := ((356695681112248494006114682501179626748259412438551 : Rat) / 2485231417892949823503566399619709934653977199397357)
def q11EdgeS001G039082P05LogH4 : Rat := ((62799264428802398949513044 : Rat) / 562436179661126186026986771)
def q11EdgeS001G039082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082P05LogP1 : Rat := ((34039508618461784180625 : Rat) / 5681173531930567535626129)
def q11EdgeS001G039082P05LogP2 : Rat := ((1158688146986334083116294756881975502625390625 : Rat) / 32275732699908439266280083111944284865636067524641)
def q11EdgeS001G039082P05LogP3 : Rat := ((39441175165450833607020227520756588751374592442615094796086181640625 : Rat) / 183364038338385740322192932301438417855809322683470464179505572453070944689)
def q11EdgeS001G039082P05LogP4 : Rat := ((1342558221966624537178113871999055725696170955313257797781818861509435425252050933837890625 : Rat) / 1041722921315938910465288555077755160757307462579718094290107421386696366974979603612832929142178881)
def q11EdgeS001G039082P05LogP5 : Rat := ((45700022167419644990116883134895021426761085362051252759549180662413444811665987573106192519212002658843994140625 : Rat) / 5918208688185501358242601392507875054026204082218403514462445689764781864256911652964891394934693231873565345912091655581649)
def q11EdgeS001G039082P05LogP6 : Rat := ((1555606298431775591754710385629847449482954999823525954717921136177884591882354458279567980799512370473356871685825786650180816650390625 : Rat) / 33622370555760995608698343417103350755737568136706061665340712372100698052907845913150590652690276925811288432779465840723033763231895137382897306721)
theorem q11EdgeS001G039082P05LogH6_exact : hsum (q11EdgeS001G039082P05LogY ^ 2) 6 0 = q11EdgeS001G039082P05LogH6 := by
  have hBridge1 : q11EdgeS001G039082P05LogY = N3.frac (184497990825) (2383521246377) := rfl
  have hInt2 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184497990825 : Int) * (184497990825 : Int) * (5681173531930567535626129 : Int) = (34039508618461784180625 : Int) * 2383521246377 * 2383521246377 := rfl
  have hBridge6 : (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) = N3.frac (34039508618461784180625) (5681173531930567535626129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P05LogY ^ 2) = (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) := pow_two q11EdgeS001G039082P05LogY
  have hBridge8 : (q11EdgeS001G039082P05LogY ^ 2) = N3.frac (34039508618461784180625) (5681173531930567535626129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G039082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G039082P05LogH5_exact : hsum (q11EdgeS001G039082P05LogY ^ 2) 5 1 = q11EdgeS001G039082P05LogH5 := by
  have hBridge1 : q11EdgeS001G039082P05LogY = N3.frac (184497990825) (2383521246377) := rfl
  have hInt2 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184497990825 : Int) * (184497990825 : Int) * (5681173531930567535626129 : Int) = (34039508618461784180625 : Int) * 2383521246377 * 2383521246377 := rfl
  have hBridge6 : (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) = N3.frac (34039508618461784180625) (5681173531930567535626129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P05LogY ^ 2) = (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) := pow_two q11EdgeS001G039082P05LogY
  have hBridge8 : (q11EdgeS001G039082P05LogY ^ 2) = N3.frac (34039508618461784180625) (5681173531930567535626129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34039508618461784180625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5681173531930567535626129 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G039082P05LogY ^ 2) * q11EdgeS001G039082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082P05LogY ^ 2) * q11EdgeS001G039082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082P05LogY ^ 2) * q11EdgeS001G039082P05LogH6)) = q11EdgeS001G039082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P05LogY ^ 2) 5 0 q11EdgeS001G039082P05LogH6 q11EdgeS001G039082P05LogH5 q11EdgeS001G039082P05LogH6_exact hBridge32
theorem q11EdgeS001G039082P05LogH4_exact : hsum (q11EdgeS001G039082P05LogY ^ 2) 4 2 = q11EdgeS001G039082P05LogH4 := by
  have hBridge1 : q11EdgeS001G039082P05LogY = N3.frac (184497990825) (2383521246377) := rfl
  have hInt2 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184497990825 : Int) * (184497990825 : Int) * (5681173531930567535626129 : Int) = (34039508618461784180625 : Int) * 2383521246377 * 2383521246377 := rfl
  have hBridge6 : (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) = N3.frac (34039508618461784180625) (5681173531930567535626129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P05LogY ^ 2) = (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) := pow_two q11EdgeS001G039082P05LogY
  have hBridge8 : (q11EdgeS001G039082P05LogY ^ 2) = N3.frac (34039508618461784180625) (5681173531930567535626129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P05LogH4 = N3.frac (62799264428802398949513044) (562436179661126186026986771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62492908851236242891887419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34039508618461784180625 : Int) * (1 : Int) * (62492908851236242891887419 : Int) = (34039508618461784180625 : Int) * 5681173531930567535626129 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G039082P05LogY ^ 2) * q11EdgeS001G039082P05LogH5) = N3.frac (34039508618461784180625) (62492908851236242891887419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62492908851236242891887419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (562436179661126186026986771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62492908851236242891887419 + (34039508618461784180625 : Int) * 9) * (562436179661126186026986771 : Int) = (62799264428802398949513044 : Int) * 9 * 62492908851236242891887419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082P05LogY ^ 2) * q11EdgeS001G039082P05LogH5)) = N3.frac (62799264428802398949513044) (562436179661126186026986771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (562436179661126186026986771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (562436179661126186026986771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62799264428802398949513044 : Int) * 562436179661126186026986771 = (62799264428802398949513044 : Int) * 562436179661126186026986771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082P05LogY ^ 2) * q11EdgeS001G039082P05LogH5)) = q11EdgeS001G039082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P05LogY ^ 2) 4 1 q11EdgeS001G039082P05LogH5 q11EdgeS001G039082P05LogH4 q11EdgeS001G039082P05LogH5_exact hBridge32
theorem q11EdgeS001G039082P05LogH3_exact : hsum (q11EdgeS001G039082P05LogY ^ 2) 3 3 = q11EdgeS001G039082P05LogH3 := by
  have hBridge1 : q11EdgeS001G039082P05LogY = N3.frac (184497990825) (2383521246377) := rfl
  have hInt2 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184497990825 : Int) * (184497990825 : Int) * (5681173531930567535626129 : Int) = (34039508618461784180625 : Int) * 2383521246377 * 2383521246377 := rfl
  have hBridge6 : (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) = N3.frac (34039508618461784180625) (5681173531930567535626129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P05LogY ^ 2) = (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) := pow_two q11EdgeS001G039082P05LogY
  have hBridge8 : (q11EdgeS001G039082P05LogY ^ 2) = N3.frac (34039508618461784180625) (5681173531930567535626129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P05LogH3 = N3.frac (356695681112248494006114682501179626748259412438551) (2485231417892949823503566399619709934653977199397357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P05LogH4 = N3.frac (62799264428802398949513044) (562436179661126186026986771) := rfl
  have hInt19 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (562436179661126186026986771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (355033059698992831929080914231387133521996742771051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34039508618461784180625 : Int) * (62799264428802398949513044 : Int) * (355033059698992831929080914231387133521996742771051 : Int) = (237517344750808868147681181398927603751809952500 : Int) * 5681173531930567535626129 * 562436179661126186026986771 := rfl
  have hBridge23 : ((q11EdgeS001G039082P05LogY ^ 2) * q11EdgeS001G039082P05LogH4) = N3.frac (237517344750808868147681181398927603751809952500) (355033059698992831929080914231387133521996742771051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (355033059698992831929080914231387133521996742771051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2485231417892949823503566399619709934653977199397357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 355033059698992831929080914231387133521996742771051 + (237517344750808868147681181398927603751809952500 : Int) * 7) * (2485231417892949823503566399619709934653977199397357 : Int) = (356695681112248494006114682501179626748259412438551 : Int) * 7 * 355033059698992831929080914231387133521996742771051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082P05LogY ^ 2) * q11EdgeS001G039082P05LogH4)) = N3.frac (356695681112248494006114682501179626748259412438551) (2485231417892949823503566399619709934653977199397357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2485231417892949823503566399619709934653977199397357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2485231417892949823503566399619709934653977199397357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (356695681112248494006114682501179626748259412438551 : Int) * 2485231417892949823503566399619709934653977199397357 = (356695681112248494006114682501179626748259412438551 : Int) * 2485231417892949823503566399619709934653977199397357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082P05LogY ^ 2) * q11EdgeS001G039082P05LogH4)) = q11EdgeS001G039082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P05LogY ^ 2) 3 2 q11EdgeS001G039082P05LogH4 q11EdgeS001G039082P05LogH3 q11EdgeS001G039082P05LogH4_exact hBridge32
theorem q11EdgeS001G039082P05LogH2_exact : hsum (q11EdgeS001G039082P05LogY ^ 2) 2 4 = q11EdgeS001G039082P05LogH2 := by
  have hBridge1 : q11EdgeS001G039082P05LogY = N3.frac (184497990825) (2383521246377) := rfl
  have hInt2 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184497990825 : Int) * (184497990825 : Int) * (5681173531930567535626129 : Int) = (34039508618461784180625 : Int) * 2383521246377 * 2383521246377 := rfl
  have hBridge6 : (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) = N3.frac (34039508618461784180625) (5681173531930567535626129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P05LogY ^ 2) = (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) := pow_two q11EdgeS001G039082P05LogY
  have hBridge8 : (q11EdgeS001G039082P05LogY ^ 2) = N3.frac (34039508618461784180625) (5681173531930567535626129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P05LogH2 = N3.frac (14179739680612644399108423577406514382858627790855903549151181069919949112928) (70595154760278510024044278936053790874486589233136128709109645394432313705265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P05LogH3 = N3.frac (356695681112248494006114682501179626748259412438551) (2485231417892949823503566399619709934653977199397357) := rfl
  have hInt19 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2485231417892949823503566399619709934653977199397357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14119030952055702004808855787210758174897317846627225741821929078886462741053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34039508618461784180625 : Int) * (356695681112248494006114682501179626748259412438551 : Int) * (14119030952055702004808855787210758174897317846627225741821929078886462741053 : Int) = (12141745711388478859913558039151241592261988845735561465850398206697274375 : Int) * 5681173531930567535626129 * 2485231417892949823503566399619709934653977199397357 := rfl
  have hBridge23 : ((q11EdgeS001G039082P05LogY ^ 2) * q11EdgeS001G039082P05LogH3) = N3.frac (12141745711388478859913558039151241592261988845735561465850398206697274375) (14119030952055702004808855787210758174897317846627225741821929078886462741053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14119030952055702004808855787210758174897317846627225741821929078886462741053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70595154760278510024044278936053790874486589233136128709109645394432313705265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14119030952055702004808855787210758174897317846627225741821929078886462741053 + (12141745711388478859913558039151241592261988845735561465850398206697274375 : Int) * 5) * (70595154760278510024044278936053790874486589233136128709109645394432313705265 : Int) = (14179739680612644399108423577406514382858627790855903549151181069919949112928 : Int) * 5 * 14119030952055702004808855787210758174897317846627225741821929078886462741053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082P05LogY ^ 2) * q11EdgeS001G039082P05LogH3)) = N3.frac (14179739680612644399108423577406514382858627790855903549151181069919949112928) (70595154760278510024044278936053790874486589233136128709109645394432313705265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70595154760278510024044278936053790874486589233136128709109645394432313705265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70595154760278510024044278936053790874486589233136128709109645394432313705265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14179739680612644399108423577406514382858627790855903549151181069919949112928 : Int) * 70595154760278510024044278936053790874486589233136128709109645394432313705265 = (14179739680612644399108423577406514382858627790855903549151181069919949112928 : Int) * 70595154760278510024044278936053790874486589233136128709109645394432313705265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082P05LogY ^ 2) * q11EdgeS001G039082P05LogH3)) = q11EdgeS001G039082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P05LogY ^ 2) 2 3 q11EdgeS001G039082P05LogH3 q11EdgeS001G039082P05LogH2 q11EdgeS001G039082P05LogH3_exact hBridge32
theorem q11EdgeS001G039082P05LogH1_exact : hsum (q11EdgeS001G039082P05LogY ^ 2) 1 5 = q11EdgeS001G039082P05LogH1 := by
  have hBridge1 : q11EdgeS001G039082P05LogY = N3.frac (184497990825) (2383521246377) := rfl
  have hInt2 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184497990825 : Int) * (184497990825 : Int) * (5681173531930567535626129 : Int) = (34039508618461784180625 : Int) * 2383521246377 * 2383521246377 := rfl
  have hBridge6 : (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) = N3.frac (34039508618461784180625) (5681173531930567535626129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P05LogY ^ 2) = (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) := pow_two q11EdgeS001G039082P05LogY
  have hBridge8 : (q11EdgeS001G039082P05LogY ^ 2) = N3.frac (34039508618461784180625) (5681173531930567535626129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P05LogH1 = N3.frac (80502267763966751299435083616029975507484805805039884948000543843917004682651984341637511035192545837) (240637994823981888317481656222961442134938023855914879781014814340326860771220288434564406631843321511) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P05LogH2 = N3.frac (14179739680612644399108423577406514382858627790855903549151181069919949112928) (70595154760278510024044278936053790874486589233136128709109645394432313705265) := rfl
  have hInt19 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70595154760278510024044278936053790874486589233136128709109645394432313705265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80212664941327296105827218740987147378312674618638293260338271446775620257073429478188135543947773837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34039508618461784180625 : Int) * (14179739680612644399108423577406514382858627790855903549151181069919949112928 : Int) * (80212664941327296105827218740987147378312674618638293260338271446775620257073429478188135543947773837 : Int) = (96534274213151731202621625014276043057377062133863895887424132380461475192851621149791830414924000 : Int) * 5681173531930567535626129 * 70595154760278510024044278936053790874486589233136128709109645394432313705265 := rfl
  have hBridge23 : ((q11EdgeS001G039082P05LogY ^ 2) * q11EdgeS001G039082P05LogH2) = N3.frac (96534274213151731202621625014276043057377062133863895887424132380461475192851621149791830414924000) (80212664941327296105827218740987147378312674618638293260338271446775620257073429478188135543947773837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80212664941327296105827218740987147378312674618638293260338271446775620257073429478188135543947773837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (240637994823981888317481656222961442134938023855914879781014814340326860771220288434564406631843321511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 80212664941327296105827218740987147378312674618638293260338271446775620257073429478188135543947773837 + (96534274213151731202621625014276043057377062133863895887424132380461475192851621149791830414924000 : Int) * 3) * (240637994823981888317481656222961442134938023855914879781014814340326860771220288434564406631843321511 : Int) = (80502267763966751299435083616029975507484805805039884948000543843917004682651984341637511035192545837 : Int) * 3 * 80212664941327296105827218740987147378312674618638293260338271446775620257073429478188135543947773837 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082P05LogY ^ 2) * q11EdgeS001G039082P05LogH2)) = N3.frac (80502267763966751299435083616029975507484805805039884948000543843917004682651984341637511035192545837) (240637994823981888317481656222961442134938023855914879781014814340326860771220288434564406631843321511) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (240637994823981888317481656222961442134938023855914879781014814340326860771220288434564406631843321511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (240637994823981888317481656222961442134938023855914879781014814340326860771220288434564406631843321511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80502267763966751299435083616029975507484805805039884948000543843917004682651984341637511035192545837 : Int) * 240637994823981888317481656222961442134938023855914879781014814340326860771220288434564406631843321511 = (80502267763966751299435083616029975507484805805039884948000543843917004682651984341637511035192545837 : Int) * 240637994823981888317481656222961442134938023855914879781014814340326860771220288434564406631843321511 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082P05LogY ^ 2) * q11EdgeS001G039082P05LogH2)) = q11EdgeS001G039082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P05LogY ^ 2) 1 4 q11EdgeS001G039082P05LogH2 q11EdgeS001G039082P05LogH1 q11EdgeS001G039082P05LogH2_exact hBridge32
theorem q11EdgeS001G039082P05LogH0_exact : hsum (q11EdgeS001G039082P05LogY ^ 2) 0 6 = q11EdgeS001G039082P05LogH0 := by
  have hBridge1 : q11EdgeS001G039082P05LogY = N3.frac (184497990825) (2383521246377) := rfl
  have hInt2 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184497990825 : Int) * (184497990825 : Int) * (5681173531930567535626129 : Int) = (34039508618461784180625 : Int) * 2383521246377 * 2383521246377 := rfl
  have hBridge6 : (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) = N3.frac (34039508618461784180625) (5681173531930567535626129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P05LogY ^ 2) = (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) := pow_two q11EdgeS001G039082P05LogY
  have hBridge8 : (q11EdgeS001G039082P05LogY ^ 2) = N3.frac (34039508618461784180625) (5681173531930567535626129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P05LogH0 = N3.frac (456615488202736026082840447544582364406133169242503695373983154972158155690996496004293255359256625578735222404759206413056348) (455702068990283604584680307223106379160017714330817070613608318111888203547782197278296637409971378854264531635231057479786973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P05LogH1 = N3.frac (80502267763966751299435083616029975507484805805039884948000543843917004682651984341637511035192545837) (240637994823981888317481656222961442134938023855914879781014814340326860771220288434564406631843321511) := rfl
  have hInt19 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (240637994823981888317481656222961442134938023855914879781014814340326860771220288434564406631843321511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (455702068990283604584680307223106379160017714330817070613608318111888203547782197278296637409971378854264531635231057479786973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34039508618461784180625 : Int) * (80502267763966751299435083616029975507484805805039884948000543843917004682651984341637511035192545837 : Int) * (455702068990283604584680307223106379160017714330817070613608318111888203547782197278296637409971378854264531635231057479786973 : Int) = (913419212452421498160140321475985246115454911686624760374836860269952143214298725996617949285246724470690769528148933269375 : Int) * 5681173531930567535626129 * 240637994823981888317481656222961442134938023855914879781014814340326860771220288434564406631843321511 := rfl
  have hBridge23 : ((q11EdgeS001G039082P05LogY ^ 2) * q11EdgeS001G039082P05LogH1) = N3.frac (913419212452421498160140321475985246115454911686624760374836860269952143214298725996617949285246724470690769528148933269375) (455702068990283604584680307223106379160017714330817070613608318111888203547782197278296637409971378854264531635231057479786973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (455702068990283604584680307223106379160017714330817070613608318111888203547782197278296637409971378854264531635231057479786973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (455702068990283604584680307223106379160017714330817070613608318111888203547782197278296637409971378854264531635231057479786973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 455702068990283604584680307223106379160017714330817070613608318111888203547782197278296637409971378854264531635231057479786973 + (913419212452421498160140321475985246115454911686624760374836860269952143214298725996617949285246724470690769528148933269375 : Int) * 1) * (455702068990283604584680307223106379160017714330817070613608318111888203547782197278296637409971378854264531635231057479786973 : Int) = (456615488202736026082840447544582364406133169242503695373983154972158155690996496004293255359256625578735222404759206413056348 : Int) * 1 * 455702068990283604584680307223106379160017714330817070613608318111888203547782197278296637409971378854264531635231057479786973 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082P05LogY ^ 2) * q11EdgeS001G039082P05LogH1)) = N3.frac (456615488202736026082840447544582364406133169242503695373983154972158155690996496004293255359256625578735222404759206413056348) (455702068990283604584680307223106379160017714330817070613608318111888203547782197278296637409971378854264531635231057479786973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (455702068990283604584680307223106379160017714330817070613608318111888203547782197278296637409971378854264531635231057479786973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (455702068990283604584680307223106379160017714330817070613608318111888203547782197278296637409971378854264531635231057479786973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (456615488202736026082840447544582364406133169242503695373983154972158155690996496004293255359256625578735222404759206413056348 : Int) * 455702068990283604584680307223106379160017714330817070613608318111888203547782197278296637409971378854264531635231057479786973 = (456615488202736026082840447544582364406133169242503695373983154972158155690996496004293255359256625578735222404759206413056348 : Int) * 455702068990283604584680307223106379160017714330817070613608318111888203547782197278296637409971378854264531635231057479786973 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082P05LogY ^ 2) * q11EdgeS001G039082P05LogH1)) = q11EdgeS001G039082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P05LogY ^ 2) 0 5 q11EdgeS001G039082P05LogH1 q11EdgeS001G039082P05LogH0 q11EdgeS001G039082P05LogH1_exact hBridge32
theorem q11EdgeS001G039082P05LogP0_exact : (q11EdgeS001G039082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G039082P05LogP0 := by
  have hBridge1 : q11EdgeS001G039082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G039082P05LogP1_exact : (q11EdgeS001G039082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G039082P05LogP1 := by
  have hBridge1 : q11EdgeS001G039082P05LogP1 = N3.frac (34039508618461784180625) (5681173531930567535626129) := rfl
  have hBridge2 : q11EdgeS001G039082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082P05LogY = N3.frac (184497990825) (2383521246377) := rfl
  have hInt4 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184497990825 : Int) * (184497990825 : Int) * (5681173531930567535626129 : Int) = (34039508618461784180625 : Int) * 2383521246377 * 2383521246377 := rfl
  have hBridge8 : (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) = N3.frac (34039508618461784180625) (5681173531930567535626129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P05LogY ^ 2) = (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) := pow_two q11EdgeS001G039082P05LogY
  have hBridge10 : (q11EdgeS001G039082P05LogY ^ 2) = N3.frac (34039508618461784180625) (5681173531930567535626129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (34039508618461784180625 : Int) * (5681173531930567535626129 : Int) = (34039508618461784180625 : Int) * 1 * 5681173531930567535626129 := rfl
  have hBridge15 : (q11EdgeS001G039082P05LogP0 * (q11EdgeS001G039082P05LogY ^ 2)) = N3.frac (34039508618461784180625) (5681173531930567535626129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34039508618461784180625 : Int) * 5681173531930567535626129 = (34039508618461784180625 : Int) * 5681173531930567535626129 := rfl
  have hBridge19 : (q11EdgeS001G039082P05LogP0 * (q11EdgeS001G039082P05LogY ^ 2)) = q11EdgeS001G039082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P05LogY ^ 2) 0 q11EdgeS001G039082P05LogP0 q11EdgeS001G039082P05LogP1 q11EdgeS001G039082P05LogP0_exact hBridge19
theorem q11EdgeS001G039082P05LogP2_exact : (q11EdgeS001G039082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G039082P05LogP2 := by
  have hBridge1 : q11EdgeS001G039082P05LogP2 = N3.frac (1158688146986334083116294756881975502625390625) (32275732699908439266280083111944284865636067524641) := rfl
  have hBridge2 : q11EdgeS001G039082P05LogP1 = N3.frac (34039508618461784180625) (5681173531930567535626129) := rfl
  have hBridge3 : q11EdgeS001G039082P05LogY = N3.frac (184497990825) (2383521246377) := rfl
  have hInt4 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184497990825 : Int) * (184497990825 : Int) * (5681173531930567535626129 : Int) = (34039508618461784180625 : Int) * 2383521246377 * 2383521246377 := rfl
  have hBridge8 : (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) = N3.frac (34039508618461784180625) (5681173531930567535626129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P05LogY ^ 2) = (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) := pow_two q11EdgeS001G039082P05LogY
  have hBridge10 : (q11EdgeS001G039082P05LogY ^ 2) = N3.frac (34039508618461784180625) (5681173531930567535626129) := hBridge9.trans hBridge8
  have hInt11 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32275732699908439266280083111944284865636067524641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34039508618461784180625 : Int) * (34039508618461784180625 : Int) * (32275732699908439266280083111944284865636067524641 : Int) = (1158688146986334083116294756881975502625390625 : Int) * 5681173531930567535626129 * 5681173531930567535626129 := rfl
  have hBridge15 : (q11EdgeS001G039082P05LogP1 * (q11EdgeS001G039082P05LogY ^ 2)) = N3.frac (1158688146986334083116294756881975502625390625) (32275732699908439266280083111944284865636067524641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32275732699908439266280083111944284865636067524641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32275732699908439266280083111944284865636067524641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1158688146986334083116294756881975502625390625 : Int) * 32275732699908439266280083111944284865636067524641 = (1158688146986334083116294756881975502625390625 : Int) * 32275732699908439266280083111944284865636067524641 := rfl
  have hBridge19 : (q11EdgeS001G039082P05LogP1 * (q11EdgeS001G039082P05LogY ^ 2)) = q11EdgeS001G039082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P05LogY ^ 2) 1 q11EdgeS001G039082P05LogP1 q11EdgeS001G039082P05LogP2 q11EdgeS001G039082P05LogP1_exact hBridge19
theorem q11EdgeS001G039082P05LogP3_exact : (q11EdgeS001G039082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G039082P05LogP3 := by
  have hBridge1 : q11EdgeS001G039082P05LogP3 = N3.frac (39441175165450833607020227520756588751374592442615094796086181640625) (183364038338385740322192932301438417855809322683470464179505572453070944689) := rfl
  have hBridge2 : q11EdgeS001G039082P05LogP2 = N3.frac (1158688146986334083116294756881975502625390625) (32275732699908439266280083111944284865636067524641) := rfl
  have hBridge3 : q11EdgeS001G039082P05LogY = N3.frac (184497990825) (2383521246377) := rfl
  have hInt4 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184497990825 : Int) * (184497990825 : Int) * (5681173531930567535626129 : Int) = (34039508618461784180625 : Int) * 2383521246377 * 2383521246377 := rfl
  have hBridge8 : (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) = N3.frac (34039508618461784180625) (5681173531930567535626129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P05LogY ^ 2) = (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) := pow_two q11EdgeS001G039082P05LogY
  have hBridge10 : (q11EdgeS001G039082P05LogY ^ 2) = N3.frac (34039508618461784180625) (5681173531930567535626129) := hBridge9.trans hBridge8
  have hInt11 : (32275732699908439266280083111944284865636067524641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183364038338385740322192932301438417855809322683470464179505572453070944689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1158688146986334083116294756881975502625390625 : Int) * (34039508618461784180625 : Int) * (183364038338385740322192932301438417855809322683470464179505572453070944689 : Int) = (39441175165450833607020227520756588751374592442615094796086181640625 : Int) * 32275732699908439266280083111944284865636067524641 * 5681173531930567535626129 := rfl
  have hBridge15 : (q11EdgeS001G039082P05LogP2 * (q11EdgeS001G039082P05LogY ^ 2)) = N3.frac (39441175165450833607020227520756588751374592442615094796086181640625) (183364038338385740322192932301438417855809322683470464179505572453070944689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183364038338385740322192932301438417855809322683470464179505572453070944689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183364038338385740322192932301438417855809322683470464179505572453070944689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39441175165450833607020227520756588751374592442615094796086181640625 : Int) * 183364038338385740322192932301438417855809322683470464179505572453070944689 = (39441175165450833607020227520756588751374592442615094796086181640625 : Int) * 183364038338385740322192932301438417855809322683470464179505572453070944689 := rfl
  have hBridge19 : (q11EdgeS001G039082P05LogP2 * (q11EdgeS001G039082P05LogY ^ 2)) = q11EdgeS001G039082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P05LogY ^ 2) 2 q11EdgeS001G039082P05LogP2 q11EdgeS001G039082P05LogP3 q11EdgeS001G039082P05LogP2_exact hBridge19
theorem q11EdgeS001G039082P05LogP4_exact : (q11EdgeS001G039082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G039082P05LogP4 := by
  have hBridge1 : q11EdgeS001G039082P05LogP4 = N3.frac (1342558221966624537178113871999055725696170955313257797781818861509435425252050933837890625) (1041722921315938910465288555077755160757307462579718094290107421386696366974979603612832929142178881) := rfl
  have hBridge2 : q11EdgeS001G039082P05LogP3 = N3.frac (39441175165450833607020227520756588751374592442615094796086181640625) (183364038338385740322192932301438417855809322683470464179505572453070944689) := rfl
  have hBridge3 : q11EdgeS001G039082P05LogY = N3.frac (184497990825) (2383521246377) := rfl
  have hInt4 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184497990825 : Int) * (184497990825 : Int) * (5681173531930567535626129 : Int) = (34039508618461784180625 : Int) * 2383521246377 * 2383521246377 := rfl
  have hBridge8 : (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) = N3.frac (34039508618461784180625) (5681173531930567535626129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P05LogY ^ 2) = (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) := pow_two q11EdgeS001G039082P05LogY
  have hBridge10 : (q11EdgeS001G039082P05LogY ^ 2) = N3.frac (34039508618461784180625) (5681173531930567535626129) := hBridge9.trans hBridge8
  have hInt11 : (183364038338385740322192932301438417855809322683470464179505572453070944689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1041722921315938910465288555077755160757307462579718094290107421386696366974979603612832929142178881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39441175165450833607020227520756588751374592442615094796086181640625 : Int) * (34039508618461784180625 : Int) * (1041722921315938910465288555077755160757307462579718094290107421386696366974979603612832929142178881 : Int) = (1342558221966624537178113871999055725696170955313257797781818861509435425252050933837890625 : Int) * 183364038338385740322192932301438417855809322683470464179505572453070944689 * 5681173531930567535626129 := rfl
  have hBridge15 : (q11EdgeS001G039082P05LogP3 * (q11EdgeS001G039082P05LogY ^ 2)) = N3.frac (1342558221966624537178113871999055725696170955313257797781818861509435425252050933837890625) (1041722921315938910465288555077755160757307462579718094290107421386696366974979603612832929142178881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1041722921315938910465288555077755160757307462579718094290107421386696366974979603612832929142178881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1041722921315938910465288555077755160757307462579718094290107421386696366974979603612832929142178881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1342558221966624537178113871999055725696170955313257797781818861509435425252050933837890625 : Int) * 1041722921315938910465288555077755160757307462579718094290107421386696366974979603612832929142178881 = (1342558221966624537178113871999055725696170955313257797781818861509435425252050933837890625 : Int) * 1041722921315938910465288555077755160757307462579718094290107421386696366974979603612832929142178881 := rfl
  have hBridge19 : (q11EdgeS001G039082P05LogP3 * (q11EdgeS001G039082P05LogY ^ 2)) = q11EdgeS001G039082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P05LogY ^ 2) 3 q11EdgeS001G039082P05LogP3 q11EdgeS001G039082P05LogP4 q11EdgeS001G039082P05LogP3_exact hBridge19
theorem q11EdgeS001G039082P05LogP5_exact : (q11EdgeS001G039082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G039082P05LogP5 := by
  have hBridge1 : q11EdgeS001G039082P05LogP5 = N3.frac (45700022167419644990116883134895021426761085362051252759549180662413444811665987573106192519212002658843994140625) (5918208688185501358242601392507875054026204082218403514462445689764781864256911652964891394934693231873565345912091655581649) := rfl
  have hBridge2 : q11EdgeS001G039082P05LogP4 = N3.frac (1342558221966624537178113871999055725696170955313257797781818861509435425252050933837890625) (1041722921315938910465288555077755160757307462579718094290107421386696366974979603612832929142178881) := rfl
  have hBridge3 : q11EdgeS001G039082P05LogY = N3.frac (184497990825) (2383521246377) := rfl
  have hInt4 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184497990825 : Int) * (184497990825 : Int) * (5681173531930567535626129 : Int) = (34039508618461784180625 : Int) * 2383521246377 * 2383521246377 := rfl
  have hBridge8 : (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) = N3.frac (34039508618461784180625) (5681173531930567535626129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P05LogY ^ 2) = (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) := pow_two q11EdgeS001G039082P05LogY
  have hBridge10 : (q11EdgeS001G039082P05LogY ^ 2) = N3.frac (34039508618461784180625) (5681173531930567535626129) := hBridge9.trans hBridge8
  have hInt11 : (1041722921315938910465288555077755160757307462579718094290107421386696366974979603612832929142178881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5918208688185501358242601392507875054026204082218403514462445689764781864256911652964891394934693231873565345912091655581649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1342558221966624537178113871999055725696170955313257797781818861509435425252050933837890625 : Int) * (34039508618461784180625 : Int) * (5918208688185501358242601392507875054026204082218403514462445689764781864256911652964891394934693231873565345912091655581649 : Int) = (45700022167419644990116883134895021426761085362051252759549180662413444811665987573106192519212002658843994140625 : Int) * 1041722921315938910465288555077755160757307462579718094290107421386696366974979603612832929142178881 * 5681173531930567535626129 := rfl
  have hBridge15 : (q11EdgeS001G039082P05LogP4 * (q11EdgeS001G039082P05LogY ^ 2)) = N3.frac (45700022167419644990116883134895021426761085362051252759549180662413444811665987573106192519212002658843994140625) (5918208688185501358242601392507875054026204082218403514462445689764781864256911652964891394934693231873565345912091655581649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5918208688185501358242601392507875054026204082218403514462445689764781864256911652964891394934693231873565345912091655581649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5918208688185501358242601392507875054026204082218403514462445689764781864256911652964891394934693231873565345912091655581649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45700022167419644990116883134895021426761085362051252759549180662413444811665987573106192519212002658843994140625 : Int) * 5918208688185501358242601392507875054026204082218403514462445689764781864256911652964891394934693231873565345912091655581649 = (45700022167419644990116883134895021426761085362051252759549180662413444811665987573106192519212002658843994140625 : Int) * 5918208688185501358242601392507875054026204082218403514462445689764781864256911652964891394934693231873565345912091655581649 := rfl
  have hBridge19 : (q11EdgeS001G039082P05LogP4 * (q11EdgeS001G039082P05LogY ^ 2)) = q11EdgeS001G039082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P05LogY ^ 2) 4 q11EdgeS001G039082P05LogP4 q11EdgeS001G039082P05LogP5 q11EdgeS001G039082P05LogP4_exact hBridge19
theorem q11EdgeS001G039082P05LogP6_exact : (q11EdgeS001G039082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G039082P05LogP6 := by
  have hBridge1 : q11EdgeS001G039082P05LogP6 = N3.frac (1555606298431775591754710385629847449482954999823525954717921136177884591882354458279567980799512370473356871685825786650180816650390625) (33622370555760995608698343417103350755737568136706061665340712372100698052907845913150590652690276925811288432779465840723033763231895137382897306721) := rfl
  have hBridge2 : q11EdgeS001G039082P05LogP5 = N3.frac (45700022167419644990116883134895021426761085362051252759549180662413444811665987573106192519212002658843994140625) (5918208688185501358242601392507875054026204082218403514462445689764781864256911652964891394934693231873565345912091655581649) := rfl
  have hBridge3 : q11EdgeS001G039082P05LogY = N3.frac (184497990825) (2383521246377) := rfl
  have hInt4 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184497990825 : Int) * (184497990825 : Int) * (5681173531930567535626129 : Int) = (34039508618461784180625 : Int) * 2383521246377 * 2383521246377 := rfl
  have hBridge8 : (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) = N3.frac (34039508618461784180625) (5681173531930567535626129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P05LogY ^ 2) = (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) := pow_two q11EdgeS001G039082P05LogY
  have hBridge10 : (q11EdgeS001G039082P05LogY ^ 2) = N3.frac (34039508618461784180625) (5681173531930567535626129) := hBridge9.trans hBridge8
  have hInt11 : (5918208688185501358242601392507875054026204082218403514462445689764781864256911652964891394934693231873565345912091655581649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33622370555760995608698343417103350755737568136706061665340712372100698052907845913150590652690276925811288432779465840723033763231895137382897306721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45700022167419644990116883134895021426761085362051252759549180662413444811665987573106192519212002658843994140625 : Int) * (34039508618461784180625 : Int) * (33622370555760995608698343417103350755737568136706061665340712372100698052907845913150590652690276925811288432779465840723033763231895137382897306721 : Int) = (1555606298431775591754710385629847449482954999823525954717921136177884591882354458279567980799512370473356871685825786650180816650390625 : Int) * 5918208688185501358242601392507875054026204082218403514462445689764781864256911652964891394934693231873565345912091655581649 * 5681173531930567535626129 := rfl
  have hBridge15 : (q11EdgeS001G039082P05LogP5 * (q11EdgeS001G039082P05LogY ^ 2)) = N3.frac (1555606298431775591754710385629847449482954999823525954717921136177884591882354458279567980799512370473356871685825786650180816650390625) (33622370555760995608698343417103350755737568136706061665340712372100698052907845913150590652690276925811288432779465840723033763231895137382897306721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33622370555760995608698343417103350755737568136706061665340712372100698052907845913150590652690276925811288432779465840723033763231895137382897306721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33622370555760995608698343417103350755737568136706061665340712372100698052907845913150590652690276925811288432779465840723033763231895137382897306721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1555606298431775591754710385629847449482954999823525954717921136177884591882354458279567980799512370473356871685825786650180816650390625 : Int) * 33622370555760995608698343417103350755737568136706061665340712372100698052907845913150590652690276925811288432779465840723033763231895137382897306721 = (1555606298431775591754710385629847449482954999823525954717921136177884591882354458279567980799512370473356871685825786650180816650390625 : Int) * 33622370555760995608698343417103350755737568136706061665340712372100698052907845913150590652690276925811288432779465840723033763231895137382897306721 := rfl
  have hBridge19 : (q11EdgeS001G039082P05LogP5 * (q11EdgeS001G039082P05LogY ^ 2)) = q11EdgeS001G039082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P05LogY ^ 2) 5 q11EdgeS001G039082P05LogP5 q11EdgeS001G039082P05LogP6 q11EdgeS001G039082P05LogP5_exact hBridge19
def q11EdgeS001G039082P05LogPositive : QI := ⟨((932681376591 : Rat) / 1099511627776), ((932681376593 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G039082P05LogPositive_exact : logPos q11EdgeS001G039082P05LogArgument q11EdgeS001G039082P05LogK = q11EdgeS001G039082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G039082P05LogArgument q11EdgeS001G039082P05LogK q11EdgeS001G039082P05LogDown q11EdgeS001G039082P05LogUp q11EdgeS001G039082P05LogY q11EdgeS001G039082P05LogH0 q11EdgeS001G039082P05LogP6 q11EdgeS001G039082P05LogPositive
    q11EdgeS001G039082P05LogDown_exact q11EdgeS001G039082P05LogUp_exact q11EdgeS001G039082P05LogY_exact q11EdgeS001G039082P05LogH0_exact q11EdgeS001G039082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P05LogDown = N3.frac (1284009618601) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G039082P05LogUp = N3.frac (642004809301) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G039082P05LogY = N3.frac (184497990825) (2383521246377) := rfl
  have hBridge7 : q11EdgeS001G039082P05LogH0 = N3.frac (456615488202736026082840447544582364406133169242503695373983154972158155690996496004293255359256625578735222404759206413056348) (455702068990283604584680307223106379160017714330817070613608318111888203547782197278296637409971378854264531635231057479786973) := rfl
  have hBridge8 : q11EdgeS001G039082P05LogP6 = N3.frac (1555606298431775591754710385629847449482954999823525954717921136177884591882354458279567980799512370473356871685825786650180816650390625) (33622370555760995608698343417103350755737568136706061665340712372100698052907845913150590652690276925811288432779465840723033763231895137382897306721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1284009618601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1284009618600 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G039082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2383521246377 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2383521246376 rfl
  have hInt15 : (0 : Int) * 2383521246377 ≤ (184497990825 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 184497990825 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G039082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (455702068990283604584680307223106379160017714330817070613608318111888203547782197278296637409971378854264531635231057479786973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1086175563456298419102385437312505792669144960787187838649735718563342474261093296130897298330943026054613858684870076048601574369408046821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (184497990825 : Int) * (456615488202736026082840447544582364406133169242503695373983154972158155690996496004293255359256625578735222404759206413056348 : Int) * (1086175563456298419102385437312505792669144960787187838649735718563342474261093296130897298330943026054613858684870076048601574369408046821 : Int) = (84244640152981287080128857581019250846659564032631618989137739069757788539126393054907246187881510984845951378337598501130351253512007100 : Int) * 2383521246377 * 455702068990283604584680307223106379160017714330817070613608318111888203547782197278296637409971378854264531635231057479786973 := rfl
  have hBridge21 : (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogH0) = N3.frac (84244640152981287080128857581019250846659564032631618989137739069757788539126393054907246187881510984845951378337598501130351253512007100) (1086175563456298419102385437312505792669144960787187838649735718563342474261093296130897298330943026054613858684870076048601574369408046821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086175563456298419102385437312505792669144960787187838649735718563342474261093296130897298330943026054613858684870076048601574369408046821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1086175563456298419102385437312505792669144960787187838649735718563342474261093296130897298330943026054613858684870076048601574369408046821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (84244640152981287080128857581019250846659564032631618989137739069757788539126393054907246187881510984845951378337598501130351253512007100 : Int) * (1086175563456298419102385437312505792669144960787187838649735718563342474261093296130897298330943026054613858684870076048601574369408046821 : Int) = (168489280305962574160257715162038501693319128065263237978275478139515577078252786109814492375763021969691902756675197002260702507024014200 : Int) * 1 * 1086175563456298419102385437312505792669144960787187838649735718563342474261093296130897298330943026054613858684870076048601574369408046821 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogH0)) = N3.frac (168489280305962574160257715162038501693319128065263237978275478139515577078252786109814492375763021969691902756675197002260702507024014200) (1086175563456298419102385437312505792669144960787187838649735718563342474261093296130897298330943026054613858684870076048601574369408046821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33622370555760995608698343417103350755737568136706061665340712372100698052907845913150590652690276925811288432779465840723033763231895137382897306721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (80139634573216794430967099284149351772338613289124593623863915015510520024818645980034961527394054786359006167194755403052461598191139413534649034399034378999817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (184497990825 : Int) * (1555606298431775591754710385629847449482954999823525954717921136177884591882354458279567980799512370473356871685825786650180816650390625 : Int) * (80139634573216794430967099284149351772338613289124593623863915015510520024818645980034961527394054786359006167194755403052461598191139413534649034399034378999817 : Int) = (287006236575377945016019502378467806580855882551328768212696379245620927001019502323061578606512209492067397019242188267933467794954776763916015625 : Int) * 2383521246377 * 33622370555760995608698343417103350755737568136706061665340712372100698052907845913150590652690276925811288432779465840723033763231895137382897306721 := rfl
  have hBridge31 : (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogP6) = N3.frac (287006236575377945016019502378467806580855882551328768212696379245620927001019502323061578606512209492067397019242188267933467794954776763916015625) (80139634573216794430967099284149351772338613289124593623863915015510520024818645980034961527394054786359006167194755403052461598191139413534649034399034378999817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2383521246377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (184497990825 : Int) * (184497990825 : Int) * (5681173531930567535626129 : Int) = (34039508618461784180625 : Int) * 2383521246377 * 2383521246377 := rfl
  have hBridge36 : (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) = N3.frac (34039508618461784180625) (5681173531930567535626129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G039082P05LogY ^ 2) = (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogY) := pow_two q11EdgeS001G039082P05LogY
  have hBridge38 : (q11EdgeS001G039082P05LogY ^ 2) = N3.frac (34039508618461784180625) (5681173531930567535626129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5681173531930567535626129 - (34039508618461784180625 : Int) * 1) * (5681173531930567535626129 : Int) = (5647134023312105751445504 : Int) * 1 * 5681173531930567535626129 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G039082P05LogY ^ 2)) = N3.frac (5647134023312105751445504) (5681173531930567535626129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (80139634573216794430967099284149351772338613289124593623863915015510520024818645980034961527394054786359006167194755403052461598191139413534649034399034378999817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5681173531930567535626129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79659467268626752163486566954588086608755644861787709990940032784776388185251561601562394985021593240344606067367014403219990806687911906508425149991949741064192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5647134023312105751445504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (287006236575377945016019502378467806580855882551328768212696379245620927001019502323061578606512209492067397019242188267933467794954776763916015625 : Int) * 5681173531930567535626129 * (79659467268626752163486566954588086608755644861787709990940032784776388185251561601562394985021593240344606067367014403219990806687911906508425149991949741064192 : Int) = (287006236575377945016019502378467806580855882551328768212696379245620927001019502323061578606512209492067397019242188267933467794954776763916015625 : Int) * 80139634573216794430967099284149351772338613289124593623863915015510520024818645980034961527394054786359006167194755403052461598191139413534649034399034378999817 * (5647134023312105751445504 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogP6) / ((1 : Rat) - (q11EdgeS001G039082P05LogY ^ 2))) = N3.frac (287006236575377945016019502378467806580855882551328768212696379245620927001019502323061578606512209492067397019242188267933467794954776763916015625) (79659467268626752163486566954588086608755644861787709990940032784776388185251561601562394985021593240344606067367014403219990806687911906508425149991949741064192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79659467268626752163486566954588086608755644861787709990940032784776388185251561601562394985021593240344606067367014403219990806687911906508425149991949741064192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39829733634313376081743283477294043304377822430893854995470016392388194092625780800781197492510796620172303033683507201609995403343955953254212574995974870532096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (287006236575377945016019502378467806580855882551328768212696379245620927001019502323061578606512209492067397019242188267933467794954776763916015625 : Int) * (39829733634313376081743283477294043304377822430893854995470016392388194092625780800781197492510796620172303033683507201609995403343955953254212574995974870532096 : Int) = (287006236575377945016019502378467806580855882551328768212696379245620927001019502323061578606512209492067397019242188267933467794954776763916015625 : Int) * 1 * 79659467268626752163486566954588086608755644861787709990940032784776388185251561601562394985021593240344606067367014403219990806687911906508425149991949741064192 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogP6) / ((1 : Rat) - (q11EdgeS001G039082P05LogY ^ 2)))) = N3.frac (287006236575377945016019502378467806580855882551328768212696379245620927001019502323061578606512209492067397019242188267933467794954776763916015625) (39829733634313376081743283477294043304377822430893854995470016392388194092625780800781197492510796620172303033683507201609995403343955953254212574995974870532096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G039082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G039082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G039082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G039082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((642004809301 : Int) * 1099511627776 - (1284009618601 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G039082P05LogUp - q11EdgeS001G039082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1284009618601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1284009618601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1284009618601 : Int) = (1 : Int) * 1099511627776 * (1284009618601 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G039082P05LogUp - q11EdgeS001G039082P05LogDown) / q11EdgeS001G039082P05LogDown) = N3.frac (1) (1284009618601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1086175563456298419102385437312505792669144960787187838649735718563342474261093296130897298330943026054613858684870076048601574369408046821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (39829733634313376081743283477294043304377822430893854995470016392388194092625780800781197492510796620172303033683507201609995403343955953254212574995974870532096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3066889489842129958294232827751641334437092327178826834651191262213890945132185121660152206923331339753267333593630054523969646057484608400574368274690065030971392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((168489280305962574160257715162038501693319128065263237978275478139515577078252786109814492375763021969691902756675197002260702507024014200 : Int) * 39829733634313376081743283477294043304377822430893854995470016392388194092625780800781197492510796620172303033683507201609995403343955953254212574995974870532096 - (287006236575377945016019502378467806580855882551328768212696379245620927001019502323061578606512209492067397019242188267933467794954776763916015625 : Int) * 1086175563456298419102385437312505792669144960787187838649735718563342474261093296130897298330943026054613858684870076048601574369408046821) * (3066889489842129958294232827751641334437092327178826834651191262213890945132185121660152206923331339753267333593630054523969646057484608400574368274690065030971392 : Int) = (475740773689563688392511998427933046563901421124642841319103443784717412088283823392895148168801830151963151892909168430314880907738398765926084150496623777875275 : Int) * 1086175563456298419102385437312505792669144960787187838649735718563342474261093296130897298330943026054613858684870076048601574369408046821 * 39829733634313376081743283477294043304377822430893854995470016392388194092625780800781197492510796620172303033683507201609995403343955953254212574995974870532096 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogP6) / ((1 : Rat) - (q11EdgeS001G039082P05LogY ^ 2))))) = N3.frac (475740773689563688392511998427933046563901421124642841319103443784717412088283823392895148168801830151963151892909168430314880907738398765926084150496623777875275) (3066889489842129958294232827751641334437092327178826834651191262213890945132185121660152206923331339753267333593630054523969646057484608400574368274690065030971392) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G039082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3066889489842129958294232827751641334437092327178826834651191262213890945132185121660152206923331339753267333593630054523969646057484608400574368274690065030971392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1462406868859353045603863157153912226885362781133092324567409163577027771535961685972286323033967656971582094952406909238800833729498199653899368417115242496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((475740773689563688392511998427933046563901421124642841319103443784717412088283823392895148168801830151963151892909168430314880907738398765926084150496623777875275 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3066889489842129958294232827751641334437092327178826834651191262213890945132185121660152206923331339753267333593630054523969646057484608400574368274690065030971392) * (1462406868859353045603863157153912226885362781133092324567409163577027771535961685972286323033967656971582094952406909238800833729498199653899368417115242496000000000000000000000 : Int) = (1240514076548845814950501361478232614594669593119272450508998747562761529027078921040116566029454775205880392357830780140235148858421677149278026161172008443927929372319072619207 : Int) * 3066889489842129958294232827751641334437092327178826834651191262213890945132185121660152206923331339753267333593630054523969646057484608400574368274690065030971392 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogP6) / ((1 : Rat) - (q11EdgeS001G039082P05LogY ^ 2))))) + ((q11EdgeS001G039082P05LogK : Rat) * L2.lo)) = N3.frac (1240514076548845814950501361478232614594669593119272450508998747562761529027078921040116566029454775205880392357830780140235148858421677149278026161172008443927929372319072619207) (1462406868859353045603863157153912226885362781133092324567409163577027771535961685972286323033967656971582094952406909238800833729498199653899368417115242496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1086175563456298419102385437312505792669144960787187838649735718563342474261093296130897298330943026054613858684870076048601574369408046821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (39829733634313376081743283477294043304377822430893854995470016392388194092625780800781197492510796620172303033683507201609995403343955953254212574995974870532096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3066889489842129958294232827751641334437092327178826834651191262213890945132185121660152206923331339753267333593630054523969646057484608400574368274690065030971392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((168489280305962574160257715162038501693319128065263237978275478139515577078252786109814492375763021969691902756675197002260702507024014200 : Int) * 39829733634313376081743283477294043304377822430893854995470016392388194092625780800781197492510796620172303033683507201609995403343955953254212574995974870532096 + (287006236575377945016019502378467806580855882551328768212696379245620927001019502323061578606512209492067397019242188267933467794954776763916015625 : Int) * 1086175563456298419102385437312505792669144960787187838649735718563342474261093296130897298330943026054613858684870076048601574369408046821) * (3066889489842129958294232827751641334437092327178826834651191262213890945132185121660152206923331339753267333593630054523969646057484608400574368274690065030971392 : Int) = (475740773689607887352944606631465513567267705166856293125016348415022167330687649015653305172159581635068554773170946809455844204731660519966507186118266844281525 : Int) * 1086175563456298419102385437312505792669144960787187838649735718563342474261093296130897298330943026054613858684870076048601574369408046821 * 39829733634313376081743283477294043304377822430893854995470016392388194092625780800781197492510796620172303033683507201609995403343955953254212574995974870532096 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogP6) / ((1 : Rat) - (q11EdgeS001G039082P05LogY ^ 2))))) = N3.frac (475740773689607887352944606631465513567267705166856293125016348415022167330687649015653305172159581635068554773170946809455844204731660519966507186118266844281525) (3066889489842129958294232827751641334437092327178826834651191262213890945132185121660152206923331339753267333593630054523969646057484608400574368274690065030971392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3066889489842129958294232827751641334437092327178826834651191262213890945132185121660152206923331339753267333593630054523969646057484608400574368274690065030971392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1284009618601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3066889489842129958294232827751641334437092327178826834651191262213890945132185121660152206923331339753267333593630054523969646057484608400574368274690065030971392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((475740773689607887352944606631465513567267705166856293125016348415022167330687649015653305172159581635068554773170946809455844204731660519966507186118266844281525 : Int) * 1284009618601 + (1 : Int) * 3066889489842129958294232827751641334437092327178826834651191262213890945132185121660152206923331339753267333593630054523969646057484608400574368274690065030971392) * (3066889489842129958294232827751641334437092327178826834651191262213890945132185121660152206923331339753267333593630054523969646057484608400574368274690065030971392 : Int) = (475740773691996412676597303942319272097235766868654454612306805596620651662347228423729653317868149817579226482223794135131304068610202174213275510713687908481717 : Int) * 3066889489842129958294232827751641334437092327178826834651191262213890945132185121660152206923331339753267333593630054523969646057484608400574368274690065030971392 * 1284009618601 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogP6) / ((1 : Rat) - (q11EdgeS001G039082P05LogY ^ 2))))) + ((q11EdgeS001G039082P05LogUp - q11EdgeS001G039082P05LogDown) / q11EdgeS001G039082P05LogDown)) = N3.frac (475740773691996412676597303942319272097235766868654454612306805596620651662347228423729653317868149817579226482223794135131304068610202174213275510713687908481717) (3066889489842129958294232827751641334437092327178826834651191262213890945132185121660152206923331339753267333593630054523969646057484608400574368274690065030971392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G039082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3066889489842129958294232827751641334437092327178826834651191262213890945132185121660152206923331339753267333593630054523969646057484608400574368274690065030971392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1462406868859353045603863157153912226885362781133092324567409163577027771535961685972286323033967656971582094952406909238800833729498199653899368417115242496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((475740773691996412676597303942319272097235766868654454612306805596620651662347228423729653317868149817579226482223794135131304068610202174213275510713687908481717 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3066889489842129958294232827751641334437092327178826834651191262213890945132185121660152206923331339753267333593630054523969646057484608400574368274690065030971392) * (1462406868859353045603863157153912226885362781133092324567409163577027771535961685972286323033967656971582094952406909238800833729498199653899368417115242496000000000000000000000 : Int) = (1240514076550005828286278737178338451220545342026248794916862581056510225549178700308881250751496145973128654189227816237079674431420407552611290038217901511768036512037457392953 : Int) * 3066889489842129958294232827751641334437092327178826834651191262213890945132185121660152206923331339753267333593630054523969646057484608400574368274690065030971392 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogP6) / ((1 : Rat) - (q11EdgeS001G039082P05LogY ^ 2))))) + ((q11EdgeS001G039082P05LogUp - q11EdgeS001G039082P05LogDown) / q11EdgeS001G039082P05LogDown)) + ((q11EdgeS001G039082P05LogK : Rat) * L2.hi)) = N3.frac (1240514076550005828286278737178338451220545342026248794916862581056510225549178700308881250751496145973128654189227816237079674431420407552611290038217901511768036512037457392953) (1462406868859353045603863157153912226885362781133092324567409163577027771535961685972286323033967656971582094952406909238800833729498199653899368417115242496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1462406868859353045603863157153912226885362781133092324567409163577027771535961685972286323033967656971582094952406909238800833729498199653899368417115242496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (932681376591 : Int) * 1462406868859353045603863157153912226885362781133092324567409163577027771535961685972286323033967656971582094952406909238800833729498199653899368417115242496000000000000000000000 ≤ (1240514076548845814950501361478232614594669593119272450508998747562761529027078921040116566029454775205880392357830780140235148858421677149278026161172008443927929372319072619207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1387521830791538544337498231931139727814069313754265409307081881876426321571078468906539091567649241141522994721564519826001031751603191398034475852351636251705491595040372293632 rfl
  have hInt114 : (1240514076548845814950501361478232614594669593119272450508998747562761529027078921040116566029454775205880392357830780140235148858421677149278026161172008443927929372319072619207 : Int) * 1099511627776 < ((932681376591 : Int)+1) * 1462406868859353045603863157153912226885362781133092324567409163577027771535961685972286323033967656971582094952406909238800833729498199653899368417115242496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74885038067814501266364925222772499071293467378826915260327281700601449964883217065747231466318415830059100230842389412799801977895008255864892564763606244294508404959627706367 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogP6) / ((1 : Rat) - (q11EdgeS001G039082P05LogY ^ 2))))) + ((q11EdgeS001G039082P05LogK : Rat) * L2.lo))) = N3.frac (932681376591) 1099511627776 := root129_rdn_cert (932681376591 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1462406868859353045603863157153912226885362781133092324567409163577027771535961685972286323033967656971582094952406909238800833729498199653899368417115242496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((932681376593 : Int)-1) * 1462406868859353045603863157153912226885362781133092324567409163577027771535961685972286323033967656971582094952406909238800833729498199653899368417115242496000000000000000000000 < (1240514076550005828286278737178338451220545342026248794916862581056510225549178700308881250751496145973128654189227816237079674431420407552611290038217901511768036512037457392953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1200563112994635513110511118772191703161319774837531504410731151591556811324874274369398446445159978715946922752511500549493377372442973401805716711746991445706196409998301462527 rfl
  have hInt118 : (1240514076550005828286278737178338451220545342026248794916862581056510225549178700308881250751496145973128654189227816237079674431420407552611290038217901511768036512037457392953 : Int) * 1099511627776 ≤ (932681376593 : Int) * 1462406868859353045603863157153912226885362781133092324567409163577027771535961685972286323033967656971582094952406909238800833729498199653899368417115242496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 261843755864717532493352038381720523724043006295560820156678011985470960211087411602887876588807678255635172199895408689307456357055226252093651705368251050293803590001698537472 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogP6) / ((1 : Rat) - (q11EdgeS001G039082P05LogY ^ 2))))) + ((q11EdgeS001G039082P05LogUp - q11EdgeS001G039082P05LogDown) / q11EdgeS001G039082P05LogDown)) + ((q11EdgeS001G039082P05LogK : Rat) * L2.hi))) = N3.frac (932681376593) 1099511627776 := root129_rup_cert (932681376593 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G039082P05LogPositive.lo = N3.frac (932681376591) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G039082P05LogPositive.hi = N3.frac (932681376593) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (932681376591 : Int) * 1099511627776 = (932681376591 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogP6) / ((1 : Rat) - (q11EdgeS001G039082P05LogY ^ 2))))) + ((q11EdgeS001G039082P05LogK : Rat) * L2.lo))) = q11EdgeS001G039082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (932681376593 : Int) * 1099511627776 = (932681376593 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082P05LogY * q11EdgeS001G039082P05LogP6) / ((1 : Rat) - (q11EdgeS001G039082P05LogY ^ 2))))) + ((q11EdgeS001G039082P05LogUp - q11EdgeS001G039082P05LogDown) / q11EdgeS001G039082P05LogDown)) + ((q11EdgeS001G039082P05LogK : Rat) * L2.hi))) = q11EdgeS001G039082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G039082P05LogValue : QI := ⟨((932681376591 : Rat) / 1099511627776), ((932681376593 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G039082P05LogValue_exact : logI q11EdgeS001G039082P05LogArgument = q11EdgeS001G039082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G039082P05LogArgument q11EdgeS001G039082P05LogK q11EdgeS001G039082P05LogPositive q11EdgeS001G039082P05LogValue q11EdgeS001G039082P05LogK_exact q11EdgeS001G039082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P05LogArgument = N3.frac (14706519922047174982030147415108560529526649) (6296677775677702939479155152723129506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6296677775677702939479155152723129506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6296677775677702939479155152723129506249999 rfl
  have hInt7 : (0 : Int) * 6296677775677702939479155152723129506250000 < (14706519922047174982030147415108560529526649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14706519922047174982030147415108560529526648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G039082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082P05LogPositive.lo = N3.frac (932681376591) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G039082P05LogPositive.hi = N3.frac (932681376593) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G039082P05LogValue.lo = N3.frac (932681376591) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G039082P05LogValue.hi = N3.frac (932681376593) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (932681376591 : Int) * 1099511627776 = (932681376591 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G039082P05LogPositive.lo = q11EdgeS001G039082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (932681376593 : Int) * 1099511627776 = (932681376593 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G039082P05LogPositive.hi = q11EdgeS001G039082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G039082P05AtanMagnitude : Rat := ((293765153247862734089 : Rat) / 26886105675000000000)
def q11EdgeS001G039082P05AtanReduced : Rat := ((26886105675000000000 : Rat) / 293765153247862734089)
def q11EdgeS001G039082P05AtanRatio : Rat := ((26886105675000000000 : Rat) / 293765153247862734089)
def q11EdgeS001G039082P05AtanDown : Rat := ((100629994703 : Rat) / 1099511627776)
def q11EdgeS001G039082P05AtanUp : Rat := ((6289374669 : Rat) / 68719476736)
def q11EdgeS001G039082P05AtanIndex : Nat := 0
theorem q11EdgeS001G039082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G039082P05AtanArgument = q11EdgeS001G039082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G039082P05AtanArgument = N3.frac (293765153247862734089) (26886105675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26886105675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26886105674999999999 rfl
  have hInt5 : (0 : Int) * 26886105675000000000 ≤ (293765153247862734089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293765153247862734089 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G039082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G039082P05AtanMagnitude = N3.frac (293765153247862734089) (26886105675000000000) := rfl
  have hInt8 : (26886105675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26886105675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (293765153247862734089 : Int) * 26886105675000000000 = (293765153247862734089 : Int) * 26886105675000000000 := rfl
  have hBridge11 : q11EdgeS001G039082P05AtanArgument = q11EdgeS001G039082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G039082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G039082P05AtanMagnitude = q11EdgeS001G039082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G039082P05AtanMagnitude = N3.frac (293765153247862734089) (26886105675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26886105675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26886105674999999999 rfl
  have hInt5 : (1 : Int) * 26886105675000000000 < (293765153247862734089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266879047572862734088 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G039082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (26886105675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293765153247862734089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (293765153247862734089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 26886105675000000000 * (293765153247862734089 : Int) = (26886105675000000000 : Int) * 1 * (293765153247862734089 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G039082P05AtanMagnitude) = N3.frac (26886105675000000000) (293765153247862734089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G039082P05AtanReduced = N3.frac (26886105675000000000) (293765153247862734089) := rfl
  have hInt14 : (293765153247862734089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (293765153247862734089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (26886105675000000000 : Int) * 293765153247862734089 = (26886105675000000000 : Int) * 293765153247862734089 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G039082P05AtanMagnitude) = q11EdgeS001G039082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G039082P05AtanIndex_exact : atIdx q11EdgeS001G039082P05AtanReduced = q11EdgeS001G039082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G039082P05AtanReduced = N3.frac (26886105675000000000) (293765153247862734089) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (293765153247862734089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293765153247862734088 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (26886105675000000000 : Int) * 8 < (1 : Int) * 293765153247862734089 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78676307847862734088 rfl
  have hBridge13 : q11EdgeS001G039082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G039082P05AtanIndex]
theorem q11EdgeS001G039082P05AtanRatio_exact : (q11EdgeS001G039082P05AtanReduced - (q11EdgeS001G039082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G039082P05AtanReduced * ((q11EdgeS001G039082P05AtanIndex : Rat) / 4)) = q11EdgeS001G039082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G039082P05AtanReduced = N3.frac (26886105675000000000) (293765153247862734089) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G039082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G039082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G039082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G039082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (293765153247862734089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293765153247862734089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((26886105675000000000 : Int) * 1 - (0 : Int) * 293765153247862734089) * (293765153247862734089 : Int) = (26886105675000000000 : Int) * 293765153247862734089 * 1 := rfl
  have hBridge16 : (q11EdgeS001G039082P05AtanReduced - ((q11EdgeS001G039082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (26886105675000000000) (293765153247862734089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (293765153247862734089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26886105675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 293765153247862734089 * 1 := rfl
  have hBridge22 : (q11EdgeS001G039082P05AtanReduced * ((q11EdgeS001G039082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G039082P05AtanReduced * ((q11EdgeS001G039082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (293765153247862734089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (293765153247862734089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (26886105675000000000 : Int) * 1 * (293765153247862734089 : Int) = (26886105675000000000 : Int) * 293765153247862734089 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082P05AtanReduced - ((q11EdgeS001G039082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082P05AtanReduced * ((q11EdgeS001G039082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (26886105675000000000) (293765153247862734089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G039082P05AtanRatio = N3.frac (26886105675000000000) (293765153247862734089) := rfl
  have hInt35 : (293765153247862734089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (293765153247862734089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (26886105675000000000 : Int) * 293765153247862734089 = (26886105675000000000 : Int) * 293765153247862734089 := rfl
  have hBridge38 : ((q11EdgeS001G039082P05AtanReduced - ((q11EdgeS001G039082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082P05AtanReduced * ((q11EdgeS001G039082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G039082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G039082P05AtanDown_exact : rdn q11EdgeS001G039082P05AtanRatio = q11EdgeS001G039082P05AtanDown := by
  have hBridge1 : q11EdgeS001G039082P05AtanRatio = N3.frac (26886105675000000000) (293765153247862734089) := rfl
  have hInt2 : 0 < (293765153247862734089 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (100629994703 : Int) * 293765153247862734089 ≤ (26886105675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18391051352832469433 rfl
  have hInt4 : (26886105675000000000 : Int) * 1099511627776 < ((100629994703 : Int)+1) * 293765153247862734089 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275374101895030264655 rfl
  have hBridge5 : (rdn q11EdgeS001G039082P05AtanRatio) = N3.frac (100629994703) 1099511627776 := root129_rdn_cert (100629994703 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082P05AtanDown = N3.frac (100629994703) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100629994703 : Int) * 1099511627776 = (100629994703 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G039082P05AtanRatio) = q11EdgeS001G039082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G039082P05AtanUp_exact : rup q11EdgeS001G039082P05AtanRatio = q11EdgeS001G039082P05AtanUp := by
  have hBridge1 : q11EdgeS001G039082P05AtanRatio = N3.frac (26886105675000000000) (293765153247862734089) := rfl
  have hInt2 : 0 < (293765153247862734089 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((100629994704 : Int)-1) * 293765153247862734089 < (26886105675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18391051352832469432 rfl
  have hInt4 : (26886105675000000000 : Int) * 1099511627776 ≤ (100629994704 : Int) * 293765153247862734089 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 275374101895030264656 rfl
  have hBridge5 : (rup q11EdgeS001G039082P05AtanRatio) = N3.frac (100629994704) 1099511627776 := root129_rup_cert (100629994704 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082P05AtanUp = N3.frac (6289374669) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100629994704 : Int) * 68719476736 = (6289374669 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G039082P05AtanRatio) = q11EdgeS001G039082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G039082P05AtanH0 : Rat := ((1274662594501322761809845782040853838511960265151250251494916355527631506023798176190465733182569817051465042564388477031539 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G039082P05AtanH1 : Rat := ((350677102686425311726971534963458923291663335245863940868752337986426298133676061992656448375867309 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G039082P05AtanH2 : Rat := ((173878077590636698432894979994314271544825453534525582145579003389302212659 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G039082P05AtanH3 : Rat := ((143752483634480404816672176439751721942650311372159 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G039082P05AtanH4 : Rat := ((13207046453255588649244055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G039082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082P05AtanP1 : Rat := ((10126395833925808058209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G039082P05AtanP2 : Rat := ((102543892585349961615467998646838719132287681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G039082P05AtanP3 : Rat := ((1038400046670823410225220210606126356610264542751893268342581623329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G039082P05AtanP4 : Rat := ((10515249906555790834835969528625010900390334739883067233128002938963825252541308544357761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G039082P05AtanP5 : Rat := ((106481582846435302789473338485107132583616478166828865462488906099556264093138623707501794557621712054408910049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G039082P05AtanP6 : Rat := ((1078274656925968236521495121813256672581986052661285187021872352424312194746041203899612242783223552143866857396535866986732837042241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G039082P05AtanH6_exact : hsum (-q11EdgeS001G039082P05AtanDown ^ 2) 6 0 = q11EdgeS001G039082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G039082P05AtanDown = N3.frac (100629994703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100629994703 : Int) * (100629994703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10126395833925808058209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P05AtanDown ^ 2) = (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) := pow_two q11EdgeS001G039082P05AtanDown
  have hBridge8 : (q11EdgeS001G039082P05AtanDown ^ 2) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P05AtanDown ^ 2)) = N3.frac (-10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G039082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G039082P05AtanH5_exact : hsum (-q11EdgeS001G039082P05AtanDown ^ 2) 5 1 = q11EdgeS001G039082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G039082P05AtanDown = N3.frac (100629994703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100629994703 : Int) * (100629994703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10126395833925808058209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P05AtanDown ^ 2) = (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) := pow_two q11EdgeS001G039082P05AtanDown
  have hBridge8 : (q11EdgeS001G039082P05AtanDown ^ 2) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P05AtanDown ^ 2)) = N3.frac (-10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10126395833925808058209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P05AtanDown ^ 2)) * q11EdgeS001G039082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082P05AtanDown ^ 2)) * q11EdgeS001G039082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082P05AtanDown ^ 2)) * q11EdgeS001G039082P05AtanH6)) = q11EdgeS001G039082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P05AtanDown ^ 2) 5 0 q11EdgeS001G039082P05AtanH6 q11EdgeS001G039082P05AtanH5 q11EdgeS001G039082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_21cdf4961cb66b82 : q11EdgeS001G039082P05AtanH4 = N3.frac (13207046453255588649244055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G039082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P05AtanH4_exact : hsum (-q11EdgeS001G039082P05AtanDown ^ 2) 4 2 = q11EdgeS001G039082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G039082P05AtanDown = N3.frac (100629994703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100629994703 : Int) * (100629994703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10126395833925808058209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P05AtanDown ^ 2) = (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) := pow_two q11EdgeS001G039082P05AtanDown
  have hBridge8 : (q11EdgeS001G039082P05AtanDown ^ 2) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P05AtanDown ^ 2)) = N3.frac (-10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P05AtanH4 = N3.frac (13207046453255588649244055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_21cdf4961cb66b82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10126395833925808058209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10126395833925808058209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P05AtanDown ^ 2)) * q11EdgeS001G039082P05AtanH5) = N3.frac (-10126395833925808058209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10126395833925808058209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13207046453255588649244055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082P05AtanDown ^ 2)) * q11EdgeS001G039082P05AtanH5)) = N3.frac (13207046453255588649244055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13207046453255588649244055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13207046453255588649244055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082P05AtanDown ^ 2)) * q11EdgeS001G039082P05AtanH5)) = q11EdgeS001G039082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P05AtanDown ^ 2) 4 1 q11EdgeS001G039082P05AtanH5 q11EdgeS001G039082P05AtanH4 q11EdgeS001G039082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_711c436e1244df0f : q11EdgeS001G039082P05AtanH3 = N3.frac (143752483634480404816672176439751721942650311372159) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G039082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P05AtanH3_exact : hsum (-q11EdgeS001G039082P05AtanDown ^ 2) 3 3 = q11EdgeS001G039082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G039082P05AtanDown = N3.frac (100629994703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100629994703 : Int) * (100629994703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10126395833925808058209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P05AtanDown ^ 2) = (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) := pow_two q11EdgeS001G039082P05AtanDown
  have hBridge8 : (q11EdgeS001G039082P05AtanDown ^ 2) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P05AtanDown ^ 2)) = N3.frac (-10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P05AtanH3 = N3.frac (143752483634480404816672176439751721942650311372159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_711c436e1244df0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P05AtanH4 = N3.frac (13207046453255588649244055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_21cdf4961cb66b82
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10126395833925808058209 : Int) * (13207046453255588649244055 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-133739780182712012213231714165756714755287197495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P05AtanDown ^ 2)) * q11EdgeS001G039082P05AtanH4) = N3.frac (-133739780182712012213231714165756714755287197495) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-133739780182712012213231714165756714755287197495 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143752483634480404816672176439751721942650311372159 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082P05AtanDown ^ 2)) * q11EdgeS001G039082P05AtanH4)) = N3.frac (143752483634480404816672176439751721942650311372159) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143752483634480404816672176439751721942650311372159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143752483634480404816672176439751721942650311372159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082P05AtanDown ^ 2)) * q11EdgeS001G039082P05AtanH4)) = q11EdgeS001G039082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P05AtanDown ^ 2) 3 2 q11EdgeS001G039082P05AtanH4 q11EdgeS001G039082P05AtanH3 q11EdgeS001G039082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_66cc05a0996978eb : q11EdgeS001G039082P05AtanH2 = N3.frac (173878077590636698432894979994314271544825453534525582145579003389302212659) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G039082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P05AtanH2_exact : hsum (-q11EdgeS001G039082P05AtanDown ^ 2) 2 4 = q11EdgeS001G039082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G039082P05AtanDown = N3.frac (100629994703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100629994703 : Int) * (100629994703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10126395833925808058209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P05AtanDown ^ 2) = (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) := pow_two q11EdgeS001G039082P05AtanDown
  have hBridge8 : (q11EdgeS001G039082P05AtanDown ^ 2) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P05AtanDown ^ 2)) = N3.frac (-10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P05AtanH2 = N3.frac (173878077590636698432894979994314271544825453534525582145579003389302212659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_66cc05a0996978eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P05AtanH3 = N3.frac (143752483634480404816672176439751721942650311372159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_711c436e1244df0f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10126395833925808058209 : Int) * (143752483634480404816672176439751721942650311372159 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-207956364484670039170294515846932304419090451232138941692002107733429033 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P05AtanDown ^ 2)) * q11EdgeS001G039082P05AtanH3) = N3.frac (-207956364484670039170294515846932304419090451232138941692002107733429033) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-207956364484670039170294515846932304419090451232138941692002107733429033 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173878077590636698432894979994314271544825453534525582145579003389302212659 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082P05AtanDown ^ 2)) * q11EdgeS001G039082P05AtanH3)) = N3.frac (173878077590636698432894979994314271544825453534525582145579003389302212659) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173878077590636698432894979994314271544825453534525582145579003389302212659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173878077590636698432894979994314271544825453534525582145579003389302212659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082P05AtanDown ^ 2)) * q11EdgeS001G039082P05AtanH3)) = q11EdgeS001G039082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P05AtanDown ^ 2) 2 3 q11EdgeS001G039082P05AtanH3 q11EdgeS001G039082P05AtanH2 q11EdgeS001G039082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c274c75016b7b436 : q11EdgeS001G039082P05AtanH1 = N3.frac (350677102686425311726971534963458923291663335245863940868752337986426298133676061992656448375867309) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G039082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P05AtanH1_exact : hsum (-q11EdgeS001G039082P05AtanDown ^ 2) 1 5 = q11EdgeS001G039082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G039082P05AtanDown = N3.frac (100629994703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100629994703 : Int) * (100629994703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10126395833925808058209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P05AtanDown ^ 2) = (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) := pow_two q11EdgeS001G039082P05AtanDown
  have hBridge8 : (q11EdgeS001G039082P05AtanDown ^ 2) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P05AtanDown ^ 2)) = N3.frac (-10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P05AtanH1 = N3.frac (350677102686425311726971534963458923291663335245863940868752337986426298133676061992656448375867309) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c274c75016b7b436
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P05AtanH2 = N3.frac (173878077590636698432894979994314271544825453534525582145579003389302212659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_66cc05a0996978eb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-10126395833925808058209 : Int) * (173878077590636698432894979994314271544825453534525582145579003389302212659 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1760758240524851868207046554517175617782910942983766172509527304239956620129628761132295968667731 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P05AtanDown ^ 2)) * q11EdgeS001G039082P05AtanH2) = N3.frac (-1760758240524851868207046554517175617782910942983766172509527304239956620129628761132295968667731) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1760758240524851868207046554517175617782910942983766172509527304239956620129628761132295968667731 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350677102686425311726971534963458923291663335245863940868752337986426298133676061992656448375867309 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082P05AtanDown ^ 2)) * q11EdgeS001G039082P05AtanH2)) = N3.frac (350677102686425311726971534963458923291663335245863940868752337986426298133676061992656448375867309) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350677102686425311726971534963458923291663335245863940868752337986426298133676061992656448375867309 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350677102686425311726971534963458923291663335245863940868752337986426298133676061992656448375867309 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082P05AtanDown ^ 2)) * q11EdgeS001G039082P05AtanH2)) = q11EdgeS001G039082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P05AtanDown ^ 2) 1 4 q11EdgeS001G039082P05AtanH2 q11EdgeS001G039082P05AtanH1 q11EdgeS001G039082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_219d7ea1c376c5b7 : q11EdgeS001G039082P05AtanH0 = N3.frac (1274662594501322761809845782040853838511960265151250251494916355527631506023798176190465733182569817051465042564388477031539) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G039082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P05AtanH0_exact : hsum (-q11EdgeS001G039082P05AtanDown ^ 2) 0 6 = q11EdgeS001G039082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G039082P05AtanDown = N3.frac (100629994703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100629994703 : Int) * (100629994703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10126395833925808058209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P05AtanDown ^ 2) = (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) := pow_two q11EdgeS001G039082P05AtanDown
  have hBridge8 : (q11EdgeS001G039082P05AtanDown ^ 2) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P05AtanDown ^ 2)) = N3.frac (-10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P05AtanH0 = N3.frac (1274662594501322761809845782040853838511960265151250251494916355527631506023798176190465733182569817051465042564388477031539) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_219d7ea1c376c5b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P05AtanH1 = N3.frac (350677102686425311726971534963458923291663335245863940868752337986426298133676061992656448375867309) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c274c75016b7b436
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-10126395833925808058209 : Int) * (350677102686425311726971534963458923291663335245863940868752337986426298133676061992656448375867309 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-3551095151696990069834208100637039281244102299215387356260025959989066874538215151208716691098409509307027562121532189581 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P05AtanDown ^ 2)) * q11EdgeS001G039082P05AtanH1) = N3.frac (-3551095151696990069834208100637039281244102299215387356260025959989066874538215151208716691098409509307027562121532189581) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-3551095151696990069834208100637039281244102299215387356260025959989066874538215151208716691098409509307027562121532189581 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1274662594501322761809845782040853838511960265151250251494916355527631506023798176190465733182569817051465042564388477031539 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082P05AtanDown ^ 2)) * q11EdgeS001G039082P05AtanH1)) = N3.frac (1274662594501322761809845782040853838511960265151250251494916355527631506023798176190465733182569817051465042564388477031539) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1274662594501322761809845782040853838511960265151250251494916355527631506023798176190465733182569817051465042564388477031539 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1274662594501322761809845782040853838511960265151250251494916355527631506023798176190465733182569817051465042564388477031539 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082P05AtanDown ^ 2)) * q11EdgeS001G039082P05AtanH1)) = q11EdgeS001G039082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P05AtanDown ^ 2) 0 5 q11EdgeS001G039082P05AtanH1 q11EdgeS001G039082P05AtanH0 q11EdgeS001G039082P05AtanH1_exact hBridge33
theorem q11EdgeS001G039082P05AtanP0_exact : (q11EdgeS001G039082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G039082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G039082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2907f6d659ed5a9d : q11EdgeS001G039082P05AtanP1 = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G039082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P05AtanP1_exact : (q11EdgeS001G039082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G039082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G039082P05AtanP1 = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2907f6d659ed5a9d
  have hBridge2 : q11EdgeS001G039082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082P05AtanDown = N3.frac (100629994703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100629994703 : Int) * (100629994703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10126395833925808058209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P05AtanDown ^ 2) = (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) := pow_two q11EdgeS001G039082P05AtanDown
  have hBridge10 : (q11EdgeS001G039082P05AtanDown ^ 2) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10126395833925808058209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10126395833925808058209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P05AtanP0 * (q11EdgeS001G039082P05AtanDown ^ 2)) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10126395833925808058209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10126395833925808058209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P05AtanP0 * (q11EdgeS001G039082P05AtanDown ^ 2)) = q11EdgeS001G039082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P05AtanDown ^ 2) 0 q11EdgeS001G039082P05AtanP0 q11EdgeS001G039082P05AtanP1 q11EdgeS001G039082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1e34b0e78bb65855 : q11EdgeS001G039082P05AtanP2 = N3.frac (102543892585349961615467998646838719132287681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G039082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P05AtanP2_exact : (q11EdgeS001G039082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G039082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G039082P05AtanP2 = N3.frac (102543892585349961615467998646838719132287681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1e34b0e78bb65855
  have hBridge2 : q11EdgeS001G039082P05AtanP1 = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2907f6d659ed5a9d
  have hBridge3 : q11EdgeS001G039082P05AtanDown = N3.frac (100629994703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100629994703 : Int) * (100629994703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10126395833925808058209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P05AtanDown ^ 2) = (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) := pow_two q11EdgeS001G039082P05AtanDown
  have hBridge10 : (q11EdgeS001G039082P05AtanDown ^ 2) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10126395833925808058209 : Int) * (10126395833925808058209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (102543892585349961615467998646838719132287681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P05AtanP1 * (q11EdgeS001G039082P05AtanDown ^ 2)) = N3.frac (102543892585349961615467998646838719132287681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102543892585349961615467998646838719132287681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (102543892585349961615467998646838719132287681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P05AtanP1 * (q11EdgeS001G039082P05AtanDown ^ 2)) = q11EdgeS001G039082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P05AtanDown ^ 2) 1 q11EdgeS001G039082P05AtanP1 q11EdgeS001G039082P05AtanP2 q11EdgeS001G039082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e4037416826b4898 : q11EdgeS001G039082P05AtanP3 = N3.frac (1038400046670823410225220210606126356610264542751893268342581623329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G039082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P05AtanP3_exact : (q11EdgeS001G039082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G039082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G039082P05AtanP3 = N3.frac (1038400046670823410225220210606126356610264542751893268342581623329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e4037416826b4898
  have hBridge2 : q11EdgeS001G039082P05AtanP2 = N3.frac (102543892585349961615467998646838719132287681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1e34b0e78bb65855
  have hBridge3 : q11EdgeS001G039082P05AtanDown = N3.frac (100629994703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100629994703 : Int) * (100629994703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10126395833925808058209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P05AtanDown ^ 2) = (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) := pow_two q11EdgeS001G039082P05AtanDown
  have hBridge10 : (q11EdgeS001G039082P05AtanDown ^ 2) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102543892585349961615467998646838719132287681 : Int) * (10126395833925808058209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1038400046670823410225220210606126356610264542751893268342581623329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P05AtanP2 * (q11EdgeS001G039082P05AtanDown ^ 2)) = N3.frac (1038400046670823410225220210606126356610264542751893268342581623329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1038400046670823410225220210606126356610264542751893268342581623329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1038400046670823410225220210606126356610264542751893268342581623329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P05AtanP2 * (q11EdgeS001G039082P05AtanDown ^ 2)) = q11EdgeS001G039082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P05AtanDown ^ 2) 2 q11EdgeS001G039082P05AtanP2 q11EdgeS001G039082P05AtanP3 q11EdgeS001G039082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e455d0fc37f69645 : q11EdgeS001G039082P05AtanP4 = N3.frac (10515249906555790834835969528625010900390334739883067233128002938963825252541308544357761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G039082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P05AtanP4_exact : (q11EdgeS001G039082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G039082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G039082P05AtanP4 = N3.frac (10515249906555790834835969528625010900390334739883067233128002938963825252541308544357761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e455d0fc37f69645
  have hBridge2 : q11EdgeS001G039082P05AtanP3 = N3.frac (1038400046670823410225220210606126356610264542751893268342581623329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e4037416826b4898
  have hBridge3 : q11EdgeS001G039082P05AtanDown = N3.frac (100629994703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100629994703 : Int) * (100629994703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10126395833925808058209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P05AtanDown ^ 2) = (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) := pow_two q11EdgeS001G039082P05AtanDown
  have hBridge10 : (q11EdgeS001G039082P05AtanDown ^ 2) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1038400046670823410225220210606126356610264542751893268342581623329 : Int) * (10126395833925808058209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10515249906555790834835969528625010900390334739883067233128002938963825252541308544357761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P05AtanP3 * (q11EdgeS001G039082P05AtanDown ^ 2)) = N3.frac (10515249906555790834835969528625010900390334739883067233128002938963825252541308544357761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10515249906555790834835969528625010900390334739883067233128002938963825252541308544357761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10515249906555790834835969528625010900390334739883067233128002938963825252541308544357761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P05AtanP3 * (q11EdgeS001G039082P05AtanDown ^ 2)) = q11EdgeS001G039082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P05AtanDown ^ 2) 3 q11EdgeS001G039082P05AtanP3 q11EdgeS001G039082P05AtanP4 q11EdgeS001G039082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1617cb778c9abdad : q11EdgeS001G039082P05AtanP5 = N3.frac (106481582846435302789473338485107132583616478166828865462488906099556264093138623707501794557621712054408910049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G039082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P05AtanP5_exact : (q11EdgeS001G039082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G039082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G039082P05AtanP5 = N3.frac (106481582846435302789473338485107132583616478166828865462488906099556264093138623707501794557621712054408910049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1617cb778c9abdad
  have hBridge2 : q11EdgeS001G039082P05AtanP4 = N3.frac (10515249906555790834835969528625010900390334739883067233128002938963825252541308544357761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e455d0fc37f69645
  have hBridge3 : q11EdgeS001G039082P05AtanDown = N3.frac (100629994703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100629994703 : Int) * (100629994703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10126395833925808058209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P05AtanDown ^ 2) = (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) := pow_two q11EdgeS001G039082P05AtanDown
  have hBridge10 : (q11EdgeS001G039082P05AtanDown ^ 2) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10515249906555790834835969528625010900390334739883067233128002938963825252541308544357761 : Int) * (10126395833925808058209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (106481582846435302789473338485107132583616478166828865462488906099556264093138623707501794557621712054408910049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P05AtanP4 * (q11EdgeS001G039082P05AtanDown ^ 2)) = N3.frac (106481582846435302789473338485107132583616478166828865462488906099556264093138623707501794557621712054408910049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106481582846435302789473338485107132583616478166828865462488906099556264093138623707501794557621712054408910049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (106481582846435302789473338485107132583616478166828865462488906099556264093138623707501794557621712054408910049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P05AtanP4 * (q11EdgeS001G039082P05AtanDown ^ 2)) = q11EdgeS001G039082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P05AtanDown ^ 2) 4 q11EdgeS001G039082P05AtanP4 q11EdgeS001G039082P05AtanP5 q11EdgeS001G039082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f67d7e8164065d1b : q11EdgeS001G039082P05AtanP6 = N3.frac (1078274656925968236521495121813256672581986052661285187021872352424312194746041203899612242783223552143866857396535866986732837042241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G039082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P05AtanP6_exact : (q11EdgeS001G039082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G039082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G039082P05AtanP6 = N3.frac (1078274656925968236521495121813256672581986052661285187021872352424312194746041203899612242783223552143866857396535866986732837042241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f67d7e8164065d1b
  have hBridge2 : q11EdgeS001G039082P05AtanP5 = N3.frac (106481582846435302789473338485107132583616478166828865462488906099556264093138623707501794557621712054408910049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1617cb778c9abdad
  have hBridge3 : q11EdgeS001G039082P05AtanDown = N3.frac (100629994703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100629994703 : Int) * (100629994703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10126395833925808058209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P05AtanDown ^ 2) = (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanDown) := pow_two q11EdgeS001G039082P05AtanDown
  have hBridge10 : (q11EdgeS001G039082P05AtanDown ^ 2) = N3.frac (10126395833925808058209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106481582846435302789473338485107132583616478166828865462488906099556264093138623707501794557621712054408910049 : Int) * (10126395833925808058209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1078274656925968236521495121813256672581986052661285187021872352424312194746041203899612242783223552143866857396535866986732837042241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P05AtanP5 * (q11EdgeS001G039082P05AtanDown ^ 2)) = N3.frac (1078274656925968236521495121813256672581986052661285187021872352424312194746041203899612242783223552143866857396535866986732837042241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1078274656925968236521495121813256672581986052661285187021872352424312194746041203899612242783223552143866857396535866986732837042241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1078274656925968236521495121813256672581986052661285187021872352424312194746041203899612242783223552143866857396535866986732837042241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P05AtanP5 * (q11EdgeS001G039082P05AtanDown ^ 2)) = q11EdgeS001G039082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P05AtanDown ^ 2) 5 q11EdgeS001G039082P05AtanP5 q11EdgeS001G039082P05AtanP6 q11EdgeS001G039082P05AtanP5_exact hBridge19
def q11EdgeS001G039082P05AtanSeries : QI := ⟨((2015884737167002200283942285313047069510381549297989014459604599555227215195896170727037147055608043754888015390886918006134414606202182951516366559728167715711 : Rat) / (6435 * 2 ^ 520)), ((2015884737187198073910510386254632908946301745750611177122848088668354841776463342544854394127553064873807265663969611452392879378593160868595795180951221927041 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G039082P05AtanShifted : QI := ⟨((2015884737167002200283942285313047069510381549297989014459604599555227215195896170727037147055608043754888015390886918006134414606202182951516366559728167715711 : Rat) / (6435 * 2 ^ 520)), ((2015884737187198073910510386254632908946301745750611177122848088668354841776463342544854394127553064873807265663969611452392879378593160868595795180951221927041 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G039082P05AtanPositive : QI := ⟨((623303563696484031053433507689185687912827238907842799551221182112154764879031954637372793860464639229388333825594931420125293575420075254864888550338262512241639905467843651 : Rat) / (122737884521484375 * 2 ^ 520)), ((623303563696869236775040821480440437653917851806819012549536335796850639138107130928217991023757615854019088839866168671396650523927411417827833126662124506387315272444263357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G039082P05AtanValue : QI := ⟨((406689599681 : Rat) / 274877906944), ((813379199363 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_497d5544dc826fcb : q11EdgeS001G039082P05AtanSeries.lo = N3.frac (2015884737167002200283942285313047069510381549297989014459604599555227215195896170727037147055608043754888015390886918006134414606202182951516366559728167715711) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_43f811fa83de5b67 : q11EdgeS001G039082P05AtanSeries.hi = N3.frac (2015884737187198073910510386254632908946301745750611177122848088668354841776463342544854394127553064873807265663969611452392879378593160868595795180951221927041) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P05AtanSeries_exact : atser q11EdgeS001G039082P05AtanRatio = q11EdgeS001G039082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G039082P05AtanRatio q11EdgeS001G039082P05AtanDown q11EdgeS001G039082P05AtanUp q11EdgeS001G039082P05AtanH0 q11EdgeS001G039082P05AtanP6 q11EdgeS001G039082P05AtanSeries
    q11EdgeS001G039082P05AtanDown_exact q11EdgeS001G039082P05AtanUp_exact q11EdgeS001G039082P05AtanH0_exact q11EdgeS001G039082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P05AtanDown = N3.frac (100629994703) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G039082P05AtanUp = N3.frac (6289374669) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G039082P05AtanH0 = N3.frac (1274662594501322761809845782040853838511960265151250251494916355527631506023798176190465733182569817051465042564388477031539) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_219d7ea1c376c5b7
  have hBridge7 : q11EdgeS001G039082P05AtanP6 = N3.frac (1078274656925968236521495121813256672581986052661285187021872352424312194746041203899612242783223552143866857396535866986732837042241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f67d7e8164065d1b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (100629994703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100629994703 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G039082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (100629994703 : Int) * (1274662594501322761809845782040853838511960265151250251494916355527631506023798176190465733182569817051465042564388477031539 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (128269290132780346447418111740018014299055778884316788301760850688173623221310723061987627449265012021816606311644081980118006733937917 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanH0) = N3.frac (128269290132780346447418111740018014299055778884316788301760850688173623221310723061987627449265012021816606311644081980118006733937917) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (100629994703 : Int) * (1078274656925968236521495121813256672581986052661285187021872352424312194746041203899612242783223552143866857396535866986732837042241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (108506773014839325904304305253708358717104661812525007423183379169600685365712430778637722935029736029502166153750660665424437962836874017249423 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanP6) = N3.frac (108506773014839325904304305253708358717104661812525007423183379169600685365712430778637722935029736029502166153750660665424437962836874017249423) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (108506773014839325904304305253708358717104661812525007423183379169600685365712430778637722935029736029502166153750660665424437962836874017249423 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (108506773014839325904304305253708358717104661812525007423183379169600685365712430778637722935029736029502166153750660665424437962836874017249423 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanP6) / (13 : Rat)) = N3.frac (108506773014839325904304305253708358717104661812525007423183379169600685365712430778637722935029736029502166153750660665424437962836874017249423) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((128269290132780346447418111740018014299055778884316788301760850688173623221310723061987627449265012021816606311644081980118006733937917 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (108506773014839325904304305253708358717104661812525007423183379169600685365712430778637722935029736029502166153750660665424437962836874017249423 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2015884737167002200283942285313047069510381549297989014459604599555227215195896170727037147055608043754888015390886918006134414606202182951516366559728167715711 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanH0) - ((q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanP6) / (13 : Rat))) = N3.frac (2015884737167002200283942285313047069510381549297989014459604599555227215195896170727037147055608043754888015390886918006134414606202182951516366559728167715711) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((128269290132780346447418111740018014299055778884316788301760850688173623221310723061987627449265012021816606311644081980118006733937917 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (108506773014839325904304305253708358717104661812525007423183379169600685365712430778637722935029736029502166153750660665424437962836874017249423 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2015884737167109621989226976245692330772582720573118948074798999312576166741274075405549202362078895100593694829556125150626627760260953145099575065005244644481 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanH0) + ((q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanP6) / (13 : Rat))) = N3.frac (2015884737167109621989226976245692330772582720573118948074798999312576166741274075405549202362078895100593694829556125150626627760260953145099575065005244644481) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6289374669 : Int) * 1099511627776 - (100629994703 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G039082P05AtanUp - q11EdgeS001G039082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2015884737167109621989226976245692330772582720573118948074798999312576166741274075405549202362078895100593694829556125150626627760260953145099575065005244644481 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2015884737187198073910510386254632908946301745750611177122848088668354841776463342544854394127553064873807265663969611452392879378593160868595795180951221927041 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanH0) + ((q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G039082P05AtanUp - q11EdgeS001G039082P05AtanDown)) = N3.frac (2015884737187198073910510386254632908946301745750611177122848088668354841776463342544854394127553064873807265663969611452392879378593160868595795180951221927041) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G039082P05AtanSeries.lo = N3.frac (2015884737167002200283942285313047069510381549297989014459604599555227215195896170727037147055608043754888015390886918006134414606202182951516366559728167715711) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_497d5544dc826fcb
  have hBridge52 : q11EdgeS001G039082P05AtanSeries.hi = N3.frac (2015884737187198073910510386254632908946301745750611177122848088668354841776463342544854394127553064873807265663969611452392879378593160868595795180951221927041) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43f811fa83de5b67
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2015884737167002200283942285313047069510381549297989014459604599555227215195896170727037147055608043754888015390886918006134414606202182951516366559728167715711 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2015884737167002200283942285313047069510381549297989014459604599555227215195896170727037147055608043754888015390886918006134414606202182951516366559728167715711 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanH0) - ((q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanP6) / (13 : Rat))) = q11EdgeS001G039082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2015884737187198073910510386254632908946301745750611177122848088668354841776463342544854394127553064873807265663969611452392879378593160868595795180951221927041 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2015884737187198073910510386254632908946301745750611177122848088668354841776463342544854394127553064873807265663969611452392879378593160868595795180951221927041 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanH0) + ((q11EdgeS001G039082P05AtanDown * q11EdgeS001G039082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G039082P05AtanUp - q11EdgeS001G039082P05AtanDown)) = q11EdgeS001G039082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b1a712da03918f3c : q11EdgeS001G039082P05AtanShifted.lo = N3.frac (2015884737167002200283942285313047069510381549297989014459604599555227215195896170727037147055608043754888015390886918006134414606202182951516366559728167715711) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74f377101195f24a : q11EdgeS001G039082P05AtanShifted.hi = N3.frac (2015884737187198073910510386254632908946301745750611177122848088668354841776463342544854394127553064873807265663969611452392879378593160868595795180951221927041) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P05AtanShifted_exact : atanS q11EdgeS001G039082P05AtanReduced = q11EdgeS001G039082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G039082P05AtanReduced q11EdgeS001G039082P05AtanRatio q11EdgeS001G039082P05AtanIndex q11EdgeS001G039082P05AtanSeries q11EdgeS001G039082P05AtanShifted
    q11EdgeS001G039082P05AtanIndex_exact q11EdgeS001G039082P05AtanRatio_exact q11EdgeS001G039082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P05AtanSeries.lo = N3.frac (2015884737167002200283942285313047069510381549297989014459604599555227215195896170727037147055608043754888015390886918006134414606202182951516366559728167715711) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_497d5544dc826fcb
  have hBridge5 : q11EdgeS001G039082P05AtanSeries.hi = N3.frac (2015884737187198073910510386254632908946301745750611177122848088668354841776463342544854394127553064873807265663969611452392879378593160868595795180951221927041) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43f811fa83de5b67
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2015884737167002200283942285313047069510381549297989014459604599555227215195896170727037147055608043754888015390886918006134414606202182951516366559728167715711 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2015884737167002200283942285313047069510381549297989014459604599555227215195896170727037147055608043754888015390886918006134414606202182951516366559728167715711 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G039082P05AtanSeries.lo) = N3.frac (2015884737167002200283942285313047069510381549297989014459604599555227215195896170727037147055608043754888015390886918006134414606202182951516366559728167715711) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2015884737187198073910510386254632908946301745750611177122848088668354841776463342544854394127553064873807265663969611452392879378593160868595795180951221927041 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2015884737187198073910510386254632908946301745750611177122848088668354841776463342544854394127553064873807265663969611452392879378593160868595795180951221927041 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G039082P05AtanSeries.hi) = N3.frac (2015884737187198073910510386254632908946301745750611177122848088668354841776463342544854394127553064873807265663969611452392879378593160868595795180951221927041) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G039082P05AtanShifted.lo = N3.frac (2015884737167002200283942285313047069510381549297989014459604599555227215195896170727037147055608043754888015390886918006134414606202182951516366559728167715711) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1a712da03918f3c
  have hBridge17 : q11EdgeS001G039082P05AtanShifted.hi = N3.frac (2015884737187198073910510386254632908946301745750611177122848088668354841776463342544854394127553064873807265663969611452392879378593160868595795180951221927041) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74f377101195f24a
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2015884737167002200283942285313047069510381549297989014459604599555227215195896170727037147055608043754888015390886918006134414606202182951516366559728167715711 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2015884737167002200283942285313047069510381549297989014459604599555227215195896170727037147055608043754888015390886918006134414606202182951516366559728167715711 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G039082P05AtanSeries.lo) = q11EdgeS001G039082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2015884737187198073910510386254632908946301745750611177122848088668354841776463342544854394127553064873807265663969611452392879378593160868595795180951221927041 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2015884737187198073910510386254632908946301745750611177122848088668354841776463342544854394127553064873807265663969611452392879378593160868595795180951221927041 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G039082P05AtanSeries.hi) = q11EdgeS001G039082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G039082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9042968ace468a26 : q11EdgeS001G039082P05AtanPositive.lo = N3.frac (623303563696484031053433507689185687912827238907842799551221182112154764879031954637372793860464639229388333825594931420125293575420075254864888550338262512241639905467843651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8910c48f5b57b6a : q11EdgeS001G039082P05AtanPositive.hi = N3.frac (623303563696869236775040821480440437653917851806819012549536335796850639138107130928217991023757615854019088839866168671396650523927411417827833126662124506387315272444263357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P05AtanPositive_exact : atanP q11EdgeS001G039082P05AtanMagnitude = q11EdgeS001G039082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G039082P05AtanMagnitude q11EdgeS001G039082P05AtanReduced q11EdgeS001G039082P05AtanShifted q11EdgeS001G039082P05AtanPositive
    q11EdgeS001G039082P05AtanReduced_exact q11EdgeS001G039082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P05AtanMagnitude = N3.frac (293765153247862734089) (26886105675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26886105675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26886105674999999999 rfl
  have hInt7 : (1 : Int) * 26886105675000000000 < (293765153247862734089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266879047572862734088 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G039082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G039082P05AtanShifted.lo = N3.frac (2015884737167002200283942285313047069510381549297989014459604599555227215195896170727037147055608043754888015390886918006134414606202182951516366559728167715711) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1a712da03918f3c
  have hBridge24 : q11EdgeS001G039082P05AtanShifted.hi = N3.frac (2015884737187198073910510386254632908946301745750611177122848088668354841776463342544854394127553064873807265663969611452392879378593160868595795180951221927041) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74f377101195f24a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2015884737187198073910510386254632908946301745750611177122848088668354841776463342544854394127553064873807265663969611452392879378593160868595795180951221927041 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (623303563696484031053433507689185687912827238907842799551221182112154764879031954637372793860464639229388333825594931420125293575420075254864888550338262512241639905467843651 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082P05AtanShifted.hi) = N3.frac (623303563696484031053433507689185687912827238907842799551221182112154764879031954637372793860464639229388333825594931420125293575420075254864888550338262512241639905467843651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2015884737167002200283942285313047069510381549297989014459604599555227215195896170727037147055608043754888015390886918006134414606202182951516366559728167715711 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (623303563696869236775040821480440437653917851806819012549536335796850639138107130928217991023757615854019088839866168671396650523927411417827833126662124506387315272444263357 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082P05AtanShifted.lo) = N3.frac (623303563696869236775040821480440437653917851806819012549536335796850639138107130928217991023757615854019088839866168671396650523927411417827833126662124506387315272444263357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G039082P05AtanPositive.lo = N3.frac (623303563696484031053433507689185687912827238907842799551221182112154764879031954637372793860464639229388333825594931420125293575420075254864888550338262512241639905467843651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9042968ace468a26
  have hBridge46 : q11EdgeS001G039082P05AtanPositive.hi = N3.frac (623303563696869236775040821480440437653917851806819012549536335796850639138107130928217991023757615854019088839866168671396650523927411417827833126662124506387315272444263357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8910c48f5b57b6a
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (623303563696484031053433507689185687912827238907842799551221182112154764879031954637372793860464639229388333825594931420125293575420075254864888550338262512241639905467843651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (623303563696484031053433507689185687912827238907842799551221182112154764879031954637372793860464639229388333825594931420125293575420075254864888550338262512241639905467843651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082P05AtanShifted.hi) = q11EdgeS001G039082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (623303563696869236775040821480440437653917851806819012549536335796850639138107130928217991023757615854019088839866168671396650523927411417827833126662124506387315272444263357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (623303563696869236775040821480440437653917851806819012549536335796850639138107130928217991023757615854019088839866168671396650523927411417827833126662124506387315272444263357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082P05AtanShifted.lo) = q11EdgeS001G039082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G039082P05AtanValue_exact : atanI q11EdgeS001G039082P05AtanArgument = q11EdgeS001G039082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G039082P05AtanArgument q11EdgeS001G039082P05AtanMagnitude q11EdgeS001G039082P05AtanPositive q11EdgeS001G039082P05AtanValue
    q11EdgeS001G039082P05AtanMagnitude_exact q11EdgeS001G039082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P05AtanArgument = N3.frac (293765153247862734089) (26886105675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26886105675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26886105674999999999 rfl
  have hInt7 : (0 : Int) * 26886105675000000000 ≤ (293765153247862734089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293765153247862734089 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G039082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082P05AtanPositive.lo = N3.frac (623303563696484031053433507689185687912827238907842799551221182112154764879031954637372793860464639229388333825594931420125293575420075254864888550338262512241639905467843651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9042968ace468a26
  have hBridge10 : q11EdgeS001G039082P05AtanPositive.hi = N3.frac (623303563696869236775040821480440437653917851806819012549536335796850639138107130928217991023757615854019088839866168671396650523927411417827833126662124506387315272444263357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8910c48f5b57b6a
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1626758398724 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (623303563696484031053433507689185687912827238907842799551221182112154764879031954637372793860464639229388333825594931420125293575420075254864888550338262512241639905467843651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 401827035374686608060535732962083861298845844675598249222852797165302866496816748068554858260039917974855978481125206136510844016413033866475993004758590308587535535676850176 rfl
  have hInt13 : (623303563696484031053433507689185687912827238907842799551221182112154764879031954637372793860464639229388333825594931420125293575420075254864888550338262512241639905467843651 : Int) * 1099511627776 < ((1626758398724 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19458335861546850610161781019628149591435986650144189183646801908669553100464867144922002622303947050463137766091775002375416901042416219487388495994100891412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G039082P05AtanPositive.lo) = N3.frac (1626758398724) 1099511627776 := root129_rdn_cert (1626758398724 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1626758398726 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (623303563696869236775040821480440437653917851806819012549536335796850639138107130928217991023757615854019088839866168671396650523927411417827833126662124506387315272444263357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 404079834131539431079161980298426192475402211031439984123918164198495470800899872698996402313775633642779042756765828935253981115974778064432782837898804323696921888300204031 rfl
  have hInt17 : (623303563696869236775040821480440437653917851806819012549536335796850639138107130928217991023757615854019088839866168671396650523927411417827833126662124506387315272444263357 : Int) * 1099511627776 ≤ (1626758398726 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17205537104694027591535533683285818414879620294302454282581434875476948796381742514480458568568231382540073490451152203632279801480672021530598662853886876303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G039082P05AtanPositive.hi) = N3.frac (1626758398726) 1099511627776 := root129_rup_cert (1626758398726 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G039082P05AtanValue.lo = N3.frac (406689599681) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G039082P05AtanValue.hi = N3.frac (813379199363) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1626758398724 : Int) * 274877906944 = (406689599681 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G039082P05AtanPositive.lo) = q11EdgeS001G039082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1626758398726 : Int) * 549755813888 = (813379199363 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G039082P05AtanPositive.hi) = q11EdgeS001G039082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G039082P05 : EV := ⟨⟨((-46064870477 : Rat) / 68719476736), ((-737037927629 : Rat) / 1099511627776)⟩, ⟨((932681376591 : Rat) / 2199023255552), ((932681376593 : Rat) / 2199023255552)⟩, ⟨((406689599681 : Rat) / 274877906944), ((813379199363 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G039082P05AtU_exact : edge q11EdgeS001G039082P05U q11EdgeS001G039082Y = q11EdgeS001G039082P05 := by
  refine q11Edge082_exact q11EdgeS001G039082P05U q11EdgeS001G039082Y q11EdgeS001G039082P05LogArgument q11EdgeS001G039082P05AtanArgument q11EdgeS001G039082P05LogValue q11EdgeS001G039082P05AtanValue q11EdgeS001G039082P05
    q11EdgeS001G039082P05LogArgument_exact q11EdgeS001G039082P05AtanArgument_exact q11EdgeS001G039082P05LogValue_exact q11EdgeS001G039082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P05U = N3.frac (3818946992222215543157) (2509318189404783902500) := rfl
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
  have hInt18 : (0 : Int) * 2509318189404783902500 ≤ (3818946992222215543157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3818946992222215543157 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G039082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003727275761913561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003727275761913560 rfl
  have hInt22 : (0 : Int) * 1003727275761913561 ≤ (139807749510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139807749510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G039082P05LogValue.lo = N3.frac (932681376591) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G039082P05LogValue.hi = N3.frac (932681376593) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (932681376591 : Int) * (2199023255552 : Int) = (932681376591 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P05LogValue.lo) = N3.frac (932681376591) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (932681376593 : Int) * (2199023255552 : Int) = (932681376593 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P05LogValue.hi) = N3.frac (932681376593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G039082P05AtanValue.lo = N3.frac (406689599681) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G039082P05AtanValue.hi = N3.frac (813379199363) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((932681376591 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1266341878961 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1266341878961) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2509318189404783902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5518049054080758050398593351680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3818946992222215543157 : Int) * (-1266341878961 : Int) * (5518049054080758050398593351680000 : Int) = (-4836092509783139883767774565819877 : Int) * 2509318189404783902500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4836092509783139883767774565819877) (5518049054080758050398593351680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2155487911750296113436950528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (139807749510000000 : Int) * (406689599681 : Int) * (2155487911750296113436950528 : Int) = (444205919379089249268046875 : Int) * 1003727275761913561 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G039082Y * q11EdgeS001G039082P05AtanValue.lo) = N3.frac (444205919379089249268046875) (2155487911750296113436950528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5518049054080758050398593351680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2155487911750296113436950528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5518049054080758050398593351680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4836092509783139883767774565819877 : Int) * 2155487911750296113436950528 + (444205919379089249268046875 : Int) * 5518049054080758050398593351680000) * (5518049054080758050398593351680000 : Int) = (-3698925356172671405641574565819877 : Int) * 5518049054080758050398593351680000 * 2155487911750296113436950528 := rfl
  have hBridge57 : ((q11EdgeS001G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P05AtanValue.lo)) = N3.frac (-3698925356172671405641574565819877) (5518049054080758050398593351680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((932681376593 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1266341878959 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1266341878959) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2509318189404783902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5518049054080758050398593351680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3818946992222215543157 : Int) * (-1266341878959 : Int) * (5518049054080758050398593351680000 : Int) = (-4836092509775501989783330134733563 : Int) * 2509318189404783902500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4836092509775501989783330134733563) (5518049054080758050398593351680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4310975823500592226873901056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (139807749510000000 : Int) * (813379199363 : Int) * (4310975823500592226873901056 : Int) = (888411838759270746579140625 : Int) * 1003727275761913561 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G039082Y * q11EdgeS001G039082P05AtanValue.hi) = N3.frac (888411838759270746579140625) (4310975823500592226873901056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5518049054080758050398593351680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4310975823500592226873901056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5518049054080758050398593351680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4836092509775501989783330134733563 : Int) * 4310975823500592226873901056 + (888411838759270746579140625 : Int) * 5518049054080758050398593351680000) * (5518049054080758050398593351680000 : Int) = (-3698925356163635434162030134733563 : Int) * 5518049054080758050398593351680000 * 4310975823500592226873901056 := rfl
  have hBridge77 : ((q11EdgeS001G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P05AtanValue.hi)) = N3.frac (-3698925356163635434162030134733563) (5518049054080758050398593351680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5518049054080758050398593351680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-737037927632 : Int) * 5518049054080758050398593351680000 ≤ (-3698925356172671405641574565819877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4065299690042215005826753335656448 rfl
  have hInt80 : (-3698925356172671405641574565819877 : Int) * 1099511627776 < ((-737037927632 : Int)+1) * 5518049054080758050398593351680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1452749364038543044571840016023551 rfl
  have hBridge81 : (rdn ((q11EdgeS001G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P05AtanValue.lo))) = N3.frac (-737037927632) 1099511627776 := root129_rdn_cert (-737037927632 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5518049054080758050398593351680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-737037927629 : Int)-1) * 5518049054080758050398593351680000 < (-3698925356163635434162030134733563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2964357291892107415658528728154111 rfl
  have hInt84 : (-3698925356163635434162030134733563 : Int) * 1099511627776 ≤ (-737037927629 : Int) * 5518049054080758050398593351680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2553691762188650634740064623525888 rfl
  have hBridge85 : (rup ((q11EdgeS001G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P05AtanValue.hi))) = N3.frac (-737037927629) 1099511627776 := root129_rup_cert (-737037927629 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G039082P05.g.lo = N3.frac (-46064870477) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-737037927632 : Int) * 68719476736 = (-46064870477 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P05AtanValue.lo))) = q11EdgeS001G039082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G039082P05.g.hi = N3.frac (-737037927629) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-737037927629 : Int) * 1099511627776 = (-737037927629 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P05AtanValue.hi))) = q11EdgeS001G039082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G039082P05.l.lo = N3.frac (932681376591) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (932681376591 : Int) * 2199023255552 = (932681376591 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P05LogValue.lo) = q11EdgeS001G039082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G039082P05.l.hi = N3.frac (932681376593) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (932681376593 : Int) * 2199023255552 = (932681376593 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P05LogValue.hi) = q11EdgeS001G039082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G039082P05.a.lo = N3.frac (406689599681) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (406689599681 : Int) * 274877906944 = (406689599681 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G039082P05AtanValue.lo = q11EdgeS001G039082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G039082P05.a.hi = N3.frac (813379199363) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (813379199363 : Int) * 549755813888 = (813379199363 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G039082P05AtanValue.hi = q11EdgeS001G039082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G039082P05_exact : edge (q11EdgeS001G039082X - pinnedEdge 5) q11EdgeS001G039082Y = q11EdgeS001G039082P05 := by
  rw [q11EdgeS001G039082P05U_exact]
  exact q11EdgeS001G039082P05AtU_exact

end Li2Lean.P0.Q11Data
end
