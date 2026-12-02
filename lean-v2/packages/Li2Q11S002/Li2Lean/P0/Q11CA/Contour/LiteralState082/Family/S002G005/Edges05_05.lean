/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G005.Coordinates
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
def q11EdgeS002G005082P05U : Rat := ((152697852643540823357 : Rat) / 100431279122570402500)
def q11EdgeS002G005082P05LogArgument : Rat := ((23542801286615651991020449655005476749449 : Rat) / 10086441826195645596263098569012006250000)
def q11EdgeS002G005082P05AtanArgument : Rat := ((152697852643540823357 : Rat) / 15038852505000000000)
theorem q11EdgeS002G005082P05U_exact : q11EdgeS002G005082X - pinnedEdge 5 = q11EdgeS002G005082P05U := by
  have hBridge1 : q11EdgeS002G005082X = N3.frac (481150443751579851089) (200862558245140805000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100431279122570402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481150443751579851089 : Int) * 32 - (28 : Int) * 200862558245140805000) * (100431279122570402500 : Int) = (152697852643540823357 : Int) * 200862558245140805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G005082X - pinnedEdge 5) = N3.frac (152697852643540823357) (100431279122570402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G005082P05U = N3.frac (152697852643540823357) (100431279122570402500) := rfl
  have hInt9 : (100431279122570402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (100431279122570402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (152697852643540823357 : Int) * 100431279122570402500 = (152697852643540823357 : Int) * 100431279122570402500 := rfl
  have hBridge12 : (q11EdgeS002G005082X - pinnedEdge 5) = q11EdgeS002G005082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G005082P05LogArgument_exact : q11EdgeS002G005082P05U ^ 2 + q11EdgeS002G005082Y ^ 2 = q11EdgeS002G005082P05LogArgument := by
  have hBridge1 : q11EdgeS002G005082P05U = N3.frac (152697852643540823357) (100431279122570402500) := rfl
  have hInt2 : (100431279122570402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (100431279122570402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10086441826195645596263098569012006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152697852643540823357 : Int) * (152697852643540823357 : Int) * (10086441826195645596263098569012006250000 : Int) = (23316634201948507215995449655005476749449 : Int) * 100431279122570402500 * 100431279122570402500 := rfl
  have hBridge6 : (q11EdgeS002G005082P05U * q11EdgeS002G005082P05U) = N3.frac (23316634201948507215995449655005476749449) (10086441826195645596263098569012006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P05U ^ 2) = (q11EdgeS002G005082P05U * q11EdgeS002G005082P05U) := pow_two q11EdgeS002G005082P05U
  have hBridge8 : (q11EdgeS002G005082P05U ^ 2) = N3.frac (23316634201948507215995449655005476749449) (10086441826195645596263098569012006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt10 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613830692191303295402095771041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6015541002000000 : Int) * (6015541002000000 : Int) * (1613830692191303295402095771041921 : Int) = (36186733546743164004000000000000 : Int) * 40172511649028161 * 40172511649028161 := rfl
  have hBridge14 : (q11EdgeS002G005082Y * q11EdgeS002G005082Y) = N3.frac (36186733546743164004000000000000) (1613830692191303295402095771041921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G005082Y ^ 2) = (q11EdgeS002G005082Y * q11EdgeS002G005082Y) := pow_two q11EdgeS002G005082Y
  have hBridge16 : (q11EdgeS002G005082Y ^ 2) = N3.frac (36186733546743164004000000000000) (1613830692191303295402095771041921) := hBridge15.trans hBridge14
  have hInt17 : (10086441826195645596263098569012006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1613830692191303295402095771041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10086441826195645596263098569012006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23316634201948507215995449655005476749449 : Int) * 1613830692191303295402095771041921 + (36186733546743164004000000000000 : Int) * 10086441826195645596263098569012006250000) * (10086441826195645596263098569012006250000 : Int) = (23542801286615651991020449655005476749449 : Int) * 10086441826195645596263098569012006250000 * 1613830692191303295402095771041921 := rfl
  have hBridge21 : ((q11EdgeS002G005082P05U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = N3.frac (23542801286615651991020449655005476749449) (10086441826195645596263098569012006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G005082P05LogArgument = N3.frac (23542801286615651991020449655005476749449) (10086441826195645596263098569012006250000) := rfl
  have hInt23 : (10086441826195645596263098569012006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10086441826195645596263098569012006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23542801286615651991020449655005476749449 : Int) * 10086441826195645596263098569012006250000 = (23542801286615651991020449655005476749449 : Int) * 10086441826195645596263098569012006250000 := rfl
  have hBridge26 : ((q11EdgeS002G005082P05U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = q11EdgeS002G005082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G005082P05AtanArgument_exact : q11EdgeS002G005082P05U / q11EdgeS002G005082Y = q11EdgeS002G005082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G005082P05U = N3.frac (152697852643540823357) (100431279122570402500) := rfl
  have hBridge2 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt3 : (100431279122570402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15038852505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6015541002000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152697852643540823357 : Int) * 40172511649028161 * (15038852505000000000 : Int) = (152697852643540823357 : Int) * 100431279122570402500 * (6015541002000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G005082P05U / q11EdgeS002G005082Y) = N3.frac (152697852643540823357) (15038852505000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G005082P05AtanArgument = N3.frac (152697852643540823357) (15038852505000000000) := rfl
  have hInt10 : (15038852505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15038852505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (152697852643540823357 : Int) * 15038852505000000000 = (152697852643540823357 : Int) * 15038852505000000000 := rfl
  have hBridge13 : (q11EdgeS002G005082P05U / q11EdgeS002G005082Y) = q11EdgeS002G005082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G005082P05LogK : Int := 1
def q11EdgeS002G005082P05LogDown : Rat := ((320796771189 : Rat) / 274877906944)
def q11EdgeS002G005082P05LogUp : Rat := ((1283187084757 : Rat) / 1099511627776)
def q11EdgeS002G005082P05LogY : Rat := ((45918864245 : Rat) / 595674678133)
theorem q11EdgeS002G005082P05LogK_exact : logRed q11EdgeS002G005082P05LogArgument = q11EdgeS002G005082P05LogK := by
  have hBridge1 : q11EdgeS002G005082P05LogArgument = N3.frac (23542801286615651991020449655005476749449) (10086441826195645596263098569012006250000) := rfl
  have hInt2 : (10086441826195645596263098569012006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4224831574682734789721448042368995573049 : Int) * 23542801286615651991020449655005476749449 + (-9861195052337956173351666622943629498168 : Int) * 10086441826195645596263098569012006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G005082P05LogArgument.num = (23542801286615651991020449655005476749449 : Int) ∧ q11EdgeS002G005082P05LogArgument.den = (10086441826195645596263098569012006250000 : Nat) := N3.canonical hInt2 (4224831574682734789721448042368995573049) (-9861195052337956173351666622943629498168) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 23542801286615651991020449655005476749449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23542801286615651991020449655005476749449 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23542801286615651991020449655005476749449 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10086441826195645596263098569012006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10086441826195645596263098569012006250000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10086441826195645596263098569012006250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10086441826195645596263098569012006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23542801286615651991020449655005476749449 : Int) * 1 * (40345767304782582385052394276048025000000 : Int) = (23542801286615651991020449655005476749449 : Int) * 10086441826195645596263098569012006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G005082P05LogArgument / pow2z (2 : Int)) = N3.frac (23542801286615651991020449655005476749449) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40345767304782582385052394276048025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40345767304782582385052394276048024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23542801286615651991020449655005476749449 : Int) * 3 ≤ (4 : Int) * 40345767304782582385052394276048025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90754665359283373567148228139175669751653 rfl
  have hBridge42 : (q11EdgeS002G005082P05LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (40345767304782582385052394276048025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40345767304782582385052394276048024999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (23542801286615651991020449655005476749449 : Int) * 3 < (2 : Int) * 40345767304782582385052394276048025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10063130749718208797043439587079619751652 rfl
  have hBridge46 : (q11EdgeS002G005082P05LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G005082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G005082P05LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23542801286615651991020449655005476749449 : Int) - (Nat.log2 10086441826195645596263098569012006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS002G005082P05LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS002G005082P05LogDown_exact : rdn (q11EdgeS002G005082P05LogArgument / pow2z q11EdgeS002G005082P05LogK) = q11EdgeS002G005082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G005082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G005082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P05LogArgument = N3.frac (23542801286615651991020449655005476749449) (10086441826195645596263098569012006250000) := rfl
  have hInt10 : (10086441826195645596263098569012006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20172883652391291192526197138024012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23542801286615651991020449655005476749449 : Int) * 1 * (20172883652391291192526197138024012500000 : Int) = (23542801286615651991020449655005476749449 : Int) * 10086441826195645596263098569012006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P05LogArgument / pow2z q11EdgeS002G005082P05LogK) = N3.frac (23542801286615651991020449655005476749449) (20172883652391291192526197138024012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20172883652391291192526197138024012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1283187084756 : Int) * 20172883652391291192526197138024012500000 ≤ (23542801286615651991020449655005476749449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19732029186040294778546208780887851095424 rfl
  have hInt18 : (23542801286615651991020449655005476749449 : Int) * 1099511627776 < ((1283187084756 : Int)+1) * 20172883652391291192526197138024012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 440854466350996413979988357136161404575 rfl
  have hBridge19 : (rdn (q11EdgeS002G005082P05LogArgument / pow2z q11EdgeS002G005082P05LogK)) = N3.frac (1283187084756) 1099511627776 := root129_rdn_cert (1283187084756 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082P05LogDown = N3.frac (320796771189) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1283187084756 : Int) * 274877906944 = (320796771189 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G005082P05LogArgument / pow2z q11EdgeS002G005082P05LogK)) = q11EdgeS002G005082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082P05LogUp_exact : rup (q11EdgeS002G005082P05LogArgument / pow2z q11EdgeS002G005082P05LogK) = q11EdgeS002G005082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G005082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G005082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P05LogArgument = N3.frac (23542801286615651991020449655005476749449) (10086441826195645596263098569012006250000) := rfl
  have hInt10 : (10086441826195645596263098569012006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20172883652391291192526197138024012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23542801286615651991020449655005476749449 : Int) * 1 * (20172883652391291192526197138024012500000 : Int) = (23542801286615651991020449655005476749449 : Int) * 10086441826195645596263098569012006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P05LogArgument / pow2z q11EdgeS002G005082P05LogK) = N3.frac (23542801286615651991020449655005476749449) (20172883652391291192526197138024012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20172883652391291192526197138024012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1283187084757 : Int)-1) * 20172883652391291192526197138024012500000 < (23542801286615651991020449655005476749449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19732029186040294778546208780887851095423 rfl
  have hInt18 : (23542801286615651991020449655005476749449 : Int) * 1099511627776 ≤ (1283187084757 : Int) * 20172883652391291192526197138024012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 440854466350996413979988357136161404576 rfl
  have hBridge19 : (rup (q11EdgeS002G005082P05LogArgument / pow2z q11EdgeS002G005082P05LogK)) = N3.frac (1283187084757) 1099511627776 := root129_rup_cert (1283187084757 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082P05LogUp = N3.frac (1283187084757) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1283187084757 : Int) * 1099511627776 = (1283187084757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G005082P05LogArgument / pow2z q11EdgeS002G005082P05LogK)) = q11EdgeS002G005082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082P05LogY_exact : logCoordinate q11EdgeS002G005082P05LogDown = q11EdgeS002G005082P05LogY := by
  have hBridge1 : q11EdgeS002G005082P05LogDown = N3.frac (320796771189) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((320796771189 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (45918864245 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G005082P05LogDown - (1 : Rat)) = N3.frac (45918864245) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((320796771189 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (595674678133 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G005082P05LogDown + (1 : Rat)) = N3.frac (595674678133) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45918864245 : Int) * 274877906944 * (595674678133 : Int) = (45918864245 : Int) * 274877906944 * (595674678133 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G005082P05LogDown - (1 : Rat)) / (q11EdgeS002G005082P05LogDown + (1 : Rat))) = N3.frac (45918864245) (595674678133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G005082P05LogDown = ((q11EdgeS002G005082P05LogDown - (1 : Rat)) / (q11EdgeS002G005082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G005082P05LogDown = N3.frac (45918864245) (595674678133) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G005082P05LogY = N3.frac (45918864245) (595674678133) := rfl
  have hInt23 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45918864245 : Int) * 595674678133 = (45918864245 : Int) * 595674678133 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G005082P05LogDown = q11EdgeS002G005082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G005082P05LogH0 : Rat := ((3905594053782175237621589843024044533310759182097255287022238172405954866020168987289447093094532236707026059890427387932 : Rat) / 3897845517873420472208786857634236363759947312548345217139920055014296068322044681671007771335539924821507650531092162157)
def q11EdgeS002G005082P05LogH1 : Rat := ((3674831027777300865046112241181017248121298562399733127458234762794308646724594758171316158768231 : Rat) / 10985158946862595141809230082741269717527531276094636557140323600215596664639582826505806932113813)
def q11EdgeS002G005082P05LogH2 : Rat := ((31091100488829239399974798307824301980521655956297961248388677225641053792 : Rat) / 154795407532816063635924380857467791127861911847444605594942914137426969585)
def q11EdgeS002G005082P05LogH3 : Rat := ((12522299902840407925456097193099121397586098278079 : Rat) / 87250874781722265740192446057099917595489004191653)
def q11EdgeS002G005082P05LogH4 : Rat := ((3922088422699341286802804 : Rat) / 35128003894716461688203211)
def q11EdgeS002G005082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082P05LogP1 : Rat := ((2108542093550739420025 : Rat) / 354828322168853148365689)
def q11EdgeS002G005082P05LogP2 : Rat := ((4445949760275335148097553133419473371000625 : Rat) / 125903138213163442626540326200721381811672444721)
def q11EdgeS002G005082P05LogP3 : Rat := ((9374472215352363221880405515894748523468485551193940866412515625 : Rat) / 44673999287970003935331711647176851696352644111816624991325516345577769)
def q11EdgeS002G005082P05LogP4 : Rat := ((19766469270892310071283571064005012743118584864412989557213322536394877982713750390625 : Rat) / 15851600211922936712567431576827229029621257252661813213766700721811827798902716921364800767841)
def q11EdgeS002G005082P05LogP5 : Rat := ((41678432498553629277502455590702546866967925149045349955379275479190171505048246123108417943850429697265625 : Rat) / 5624596706888052629449908885475088547994151966159228307561212200597829824418534894186158400195584307101742641459007449)
def q11EdgeS002G005082P05LogP6 : Rat := ((87880729316413444691335642963510061683843980901439715073695721844563963976597287957768711666729326361413305981272231640869140625 : Rat) / 1995766212381544418600733068103495543922729315293341066290653444759280276770686538448298817860573002318154329907398275890088463531602427017361)
theorem q11EdgeS002G005082P05LogH6_exact : hsum (q11EdgeS002G005082P05LogY ^ 2) 6 0 = q11EdgeS002G005082P05LogH6 := by
  have hBridge1 : q11EdgeS002G005082P05LogY = N3.frac (45918864245) (595674678133) := rfl
  have hInt2 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45918864245 : Int) * (45918864245 : Int) * (354828322168853148365689 : Int) = (2108542093550739420025 : Int) * 595674678133 * 595674678133 := rfl
  have hBridge6 : (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) = N3.frac (2108542093550739420025) (354828322168853148365689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P05LogY ^ 2) = (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) := pow_two q11EdgeS002G005082P05LogY
  have hBridge8 : (q11EdgeS002G005082P05LogY ^ 2) = N3.frac (2108542093550739420025) (354828322168853148365689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G005082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G005082P05LogH5_exact : hsum (q11EdgeS002G005082P05LogY ^ 2) 5 1 = q11EdgeS002G005082P05LogH5 := by
  have hBridge1 : q11EdgeS002G005082P05LogY = N3.frac (45918864245) (595674678133) := rfl
  have hInt2 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45918864245 : Int) * (45918864245 : Int) * (354828322168853148365689 : Int) = (2108542093550739420025 : Int) * 595674678133 * 595674678133 := rfl
  have hBridge6 : (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) = N3.frac (2108542093550739420025) (354828322168853148365689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P05LogY ^ 2) = (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) := pow_two q11EdgeS002G005082P05LogY
  have hBridge8 : (q11EdgeS002G005082P05LogY ^ 2) = N3.frac (2108542093550739420025) (354828322168853148365689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2108542093550739420025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 354828322168853148365689 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G005082P05LogY ^ 2) * q11EdgeS002G005082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082P05LogY ^ 2) * q11EdgeS002G005082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082P05LogY ^ 2) * q11EdgeS002G005082P05LogH6)) = q11EdgeS002G005082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P05LogY ^ 2) 5 0 q11EdgeS002G005082P05LogH6 q11EdgeS002G005082P05LogH5 q11EdgeS002G005082P05LogH6_exact hBridge32
theorem q11EdgeS002G005082P05LogH4_exact : hsum (q11EdgeS002G005082P05LogY ^ 2) 4 2 = q11EdgeS002G005082P05LogH4 := by
  have hBridge1 : q11EdgeS002G005082P05LogY = N3.frac (45918864245) (595674678133) := rfl
  have hInt2 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45918864245 : Int) * (45918864245 : Int) * (354828322168853148365689 : Int) = (2108542093550739420025 : Int) * 595674678133 * 595674678133 := rfl
  have hBridge6 : (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) = N3.frac (2108542093550739420025) (354828322168853148365689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P05LogY ^ 2) = (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) := pow_two q11EdgeS002G005082P05LogY
  have hBridge8 : (q11EdgeS002G005082P05LogY ^ 2) = N3.frac (2108542093550739420025) (354828322168853148365689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P05LogH4 = N3.frac (3922088422699341286802804) (35128003894716461688203211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3903111543857384632022579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2108542093550739420025 : Int) * (1 : Int) * (3903111543857384632022579 : Int) = (2108542093550739420025 : Int) * 354828322168853148365689 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G005082P05LogY ^ 2) * q11EdgeS002G005082P05LogH5) = N3.frac (2108542093550739420025) (3903111543857384632022579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3903111543857384632022579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35128003894716461688203211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3903111543857384632022579 + (2108542093550739420025 : Int) * 9) * (35128003894716461688203211 : Int) = (3922088422699341286802804 : Int) * 9 * 3903111543857384632022579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082P05LogY ^ 2) * q11EdgeS002G005082P05LogH5)) = N3.frac (3922088422699341286802804) (35128003894716461688203211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35128003894716461688203211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35128003894716461688203211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3922088422699341286802804 : Int) * 35128003894716461688203211 = (3922088422699341286802804 : Int) * 35128003894716461688203211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082P05LogY ^ 2) * q11EdgeS002G005082P05LogH5)) = q11EdgeS002G005082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P05LogY ^ 2) 4 1 q11EdgeS002G005082P05LogH5 q11EdgeS002G005082P05LogH4 q11EdgeS002G005082P05LogH5_exact hBridge32
theorem q11EdgeS002G005082P05LogH3_exact : hsum (q11EdgeS002G005082P05LogY ^ 2) 3 3 = q11EdgeS002G005082P05LogH3 := by
  have hBridge1 : q11EdgeS002G005082P05LogY = N3.frac (45918864245) (595674678133) := rfl
  have hInt2 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45918864245 : Int) * (45918864245 : Int) * (354828322168853148365689 : Int) = (2108542093550739420025 : Int) * 595674678133 * 595674678133 := rfl
  have hBridge6 : (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) = N3.frac (2108542093550739420025) (354828322168853148365689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P05LogY ^ 2) = (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) := pow_two q11EdgeS002G005082P05LogY
  have hBridge8 : (q11EdgeS002G005082P05LogY ^ 2) = N3.frac (2108542093550739420025) (354828322168853148365689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P05LogH3 = N3.frac (12522299902840407925456097193099121397586098278079) (87250874781722265740192446057099917595489004191653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P05LogH4 = N3.frac (3922088422699341286802804) (35128003894716461688203211) := rfl
  have hInt19 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35128003894716461688203211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12464410683103180820027492293871416799355572027379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2108542093550739420025 : Int) * (3922088422699341286802804 : Int) * (12464410683103180820027492293871416799355572027379 : Int) = (8269888533889586489800699889672085461503750100 : Int) * 354828322168853148365689 * 35128003894716461688203211 := rfl
  have hBridge23 : ((q11EdgeS002G005082P05LogY ^ 2) * q11EdgeS002G005082P05LogH4) = N3.frac (8269888533889586489800699889672085461503750100) (12464410683103180820027492293871416799355572027379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12464410683103180820027492293871416799355572027379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87250874781722265740192446057099917595489004191653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12464410683103180820027492293871416799355572027379 + (8269888533889586489800699889672085461503750100 : Int) * 7) * (87250874781722265740192446057099917595489004191653 : Int) = (12522299902840407925456097193099121397586098278079 : Int) * 7 * 12464410683103180820027492293871416799355572027379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082P05LogY ^ 2) * q11EdgeS002G005082P05LogH4)) = N3.frac (12522299902840407925456097193099121397586098278079) (87250874781722265740192446057099917595489004191653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87250874781722265740192446057099917595489004191653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87250874781722265740192446057099917595489004191653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12522299902840407925456097193099121397586098278079 : Int) * 87250874781722265740192446057099917595489004191653 = (12522299902840407925456097193099121397586098278079 : Int) * 87250874781722265740192446057099917595489004191653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082P05LogY ^ 2) * q11EdgeS002G005082P05LogH4)) = q11EdgeS002G005082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P05LogY ^ 2) 3 2 q11EdgeS002G005082P05LogH4 q11EdgeS002G005082P05LogH3 q11EdgeS002G005082P05LogH4_exact hBridge32
theorem q11EdgeS002G005082P05LogH2_exact : hsum (q11EdgeS002G005082P05LogY ^ 2) 2 4 = q11EdgeS002G005082P05LogH2 := by
  have hBridge1 : q11EdgeS002G005082P05LogY = N3.frac (45918864245) (595674678133) := rfl
  have hInt2 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45918864245 : Int) * (45918864245 : Int) * (354828322168853148365689 : Int) = (2108542093550739420025 : Int) * 595674678133 * 595674678133 := rfl
  have hBridge6 : (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) = N3.frac (2108542093550739420025) (354828322168853148365689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P05LogY ^ 2) = (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) := pow_two q11EdgeS002G005082P05LogY
  have hBridge8 : (q11EdgeS002G005082P05LogY ^ 2) = N3.frac (2108542093550739420025) (354828322168853148365689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P05LogH2 = N3.frac (31091100488829239399974798307824301980521655956297961248388677225641053792) (154795407532816063635924380857467791127861911847444605594942914137426969585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P05LogH3 = N3.frac (12522299902840407925456097193099121397586098278079) (87250874781722265740192446057099917595489004191653) := rfl
  have hInt19 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87250874781722265740192446057099917595489004191653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30959081506563212727184876171493558225572382369488921118988582827485393917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2108542093550739420025 : Int) * (12522299902840407925456097193099121397586098278079 : Int) * (30959081506563212727184876171493558225572382369488921118988582827485393917 : Int) = (26403796453205334557984427266148750989854717361808025880018879631131975 : Int) * 354828322168853148365689 * 87250874781722265740192446057099917595489004191653 := rfl
  have hBridge23 : ((q11EdgeS002G005082P05LogY ^ 2) * q11EdgeS002G005082P05LogH3) = N3.frac (26403796453205334557984427266148750989854717361808025880018879631131975) (30959081506563212727184876171493558225572382369488921118988582827485393917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30959081506563212727184876171493558225572382369488921118988582827485393917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (154795407532816063635924380857467791127861911847444605594942914137426969585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30959081506563212727184876171493558225572382369488921118988582827485393917 + (26403796453205334557984427266148750989854717361808025880018879631131975 : Int) * 5) * (154795407532816063635924380857467791127861911847444605594942914137426969585 : Int) = (31091100488829239399974798307824301980521655956297961248388677225641053792 : Int) * 5 * 30959081506563212727184876171493558225572382369488921118988582827485393917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082P05LogY ^ 2) * q11EdgeS002G005082P05LogH3)) = N3.frac (31091100488829239399974798307824301980521655956297961248388677225641053792) (154795407532816063635924380857467791127861911847444605594942914137426969585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (154795407532816063635924380857467791127861911847444605594942914137426969585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (154795407532816063635924380857467791127861911847444605594942914137426969585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31091100488829239399974798307824301980521655956297961248388677225641053792 : Int) * 154795407532816063635924380857467791127861911847444605594942914137426969585 = (31091100488829239399974798307824301980521655956297961248388677225641053792 : Int) * 154795407532816063635924380857467791127861911847444605594942914137426969585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082P05LogY ^ 2) * q11EdgeS002G005082P05LogH3)) = q11EdgeS002G005082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P05LogY ^ 2) 2 3 q11EdgeS002G005082P05LogH3 q11EdgeS002G005082P05LogH2 q11EdgeS002G005082P05LogH3_exact hBridge32
theorem q11EdgeS002G005082P05LogH1_exact : hsum (q11EdgeS002G005082P05LogY ^ 2) 1 5 = q11EdgeS002G005082P05LogH1 := by
  have hBridge1 : q11EdgeS002G005082P05LogY = N3.frac (45918864245) (595674678133) := rfl
  have hInt2 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45918864245 : Int) * (45918864245 : Int) * (354828322168853148365689 : Int) = (2108542093550739420025 : Int) * 595674678133 * 595674678133 := rfl
  have hBridge6 : (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) = N3.frac (2108542093550739420025) (354828322168853148365689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P05LogY ^ 2) = (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) := pow_two q11EdgeS002G005082P05LogY
  have hBridge8 : (q11EdgeS002G005082P05LogY ^ 2) = N3.frac (2108542093550739420025) (354828322168853148365689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P05LogH1 = N3.frac (3674831027777300865046112241181017248121298562399733127458234762794308646724594758171316158768231) (10985158946862595141809230082741269717527531276094636557140323600215596664639582826505806932113813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P05LogH2 = N3.frac (31091100488829239399974798307824301980521655956297961248388677225641053792) (154795407532816063635924380857467791127861911847444605594942914137426969585) := rfl
  have hInt19 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (154795407532816063635924380857467791127861911847444605594942914137426969585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10985158946862595141809230082741269717527531276094636557140323600215596664639582826505806932113813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2108542093550739420025 : Int) * (31091100488829239399974798307824301980521655956297961248388677225641053792 : Int) * (10985158946862595141809230082741269717527531276094636557140323600215596664639582826505806932113813 : Int) = (13111378823102484443035546933927342278788137034854275078126896055776425178067149336047181396960 : Int) * 354828322168853148365689 * 154795407532816063635924380857467791127861911847444605594942914137426969585 := rfl
  have hBridge23 : ((q11EdgeS002G005082P05LogY ^ 2) * q11EdgeS002G005082P05LogH2) = N3.frac (13111378823102484443035546933927342278788137034854275078126896055776425178067149336047181396960) (10985158946862595141809230082741269717527531276094636557140323600215596664639582826505806932113813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10985158946862595141809230082741269717527531276094636557140323600215596664639582826505806932113813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10985158946862595141809230082741269717527531276094636557140323600215596664639582826505806932113813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10985158946862595141809230082741269717527531276094636557140323600215596664639582826505806932113813 + (13111378823102484443035546933927342278788137034854275078126896055776425178067149336047181396960 : Int) * 3) * (10985158946862595141809230082741269717527531276094636557140323600215596664639582826505806932113813 : Int) = (3674831027777300865046112241181017248121298562399733127458234762794308646724594758171316158768231 : Int) * 3 * 10985158946862595141809230082741269717527531276094636557140323600215596664639582826505806932113813 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082P05LogY ^ 2) * q11EdgeS002G005082P05LogH2)) = N3.frac (3674831027777300865046112241181017248121298562399733127458234762794308646724594758171316158768231) (10985158946862595141809230082741269717527531276094636557140323600215596664639582826505806932113813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10985158946862595141809230082741269717527531276094636557140323600215596664639582826505806932113813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10985158946862595141809230082741269717527531276094636557140323600215596664639582826505806932113813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3674831027777300865046112241181017248121298562399733127458234762794308646724594758171316158768231 : Int) * 10985158946862595141809230082741269717527531276094636557140323600215596664639582826505806932113813 = (3674831027777300865046112241181017248121298562399733127458234762794308646724594758171316158768231 : Int) * 10985158946862595141809230082741269717527531276094636557140323600215596664639582826505806932113813 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082P05LogY ^ 2) * q11EdgeS002G005082P05LogH2)) = q11EdgeS002G005082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P05LogY ^ 2) 1 4 q11EdgeS002G005082P05LogH2 q11EdgeS002G005082P05LogH1 q11EdgeS002G005082P05LogH2_exact hBridge32
theorem q11EdgeS002G005082P05LogH0_exact : hsum (q11EdgeS002G005082P05LogY ^ 2) 0 6 = q11EdgeS002G005082P05LogH0 := by
  have hBridge1 : q11EdgeS002G005082P05LogY = N3.frac (45918864245) (595674678133) := rfl
  have hInt2 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45918864245 : Int) * (45918864245 : Int) * (354828322168853148365689 : Int) = (2108542093550739420025 : Int) * 595674678133 * 595674678133 := rfl
  have hBridge6 : (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) = N3.frac (2108542093550739420025) (354828322168853148365689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P05LogY ^ 2) = (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) := pow_two q11EdgeS002G005082P05LogY
  have hBridge8 : (q11EdgeS002G005082P05LogY ^ 2) = N3.frac (2108542093550739420025) (354828322168853148365689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P05LogH0 = N3.frac (3905594053782175237621589843024044533310759182097255287022238172405954866020168987289447093094532236707026059890427387932) (3897845517873420472208786857634236363759947312548345217139920055014296068322044681671007771335539924821507650531092162157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P05LogH1 = N3.frac (3674831027777300865046112241181017248121298562399733127458234762794308646724594758171316158768231) (10985158946862595141809230082741269717527531276094636557140323600215596664639582826505806932113813) := rfl
  have hInt19 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10985158946862595141809230082741269717527531276094636557140323600215596664639582826505806932113813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3897845517873420472208786857634236363759947312548345217139920055014296068322044681671007771335539924821507650531092162157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2108542093550739420025 : Int) * (3674831027777300865046112241181017248121298562399733127458234762794308646724594758171316158768231 : Int) * (3897845517873420472208786857634236363759947312548345217139920055014296068322044681671007771335539924821507650531092162157 : Int) = (7748535908754765412802985389808169550811869548910069882318117391658797698124305618439321758992311885518409359335225775 : Int) * 354828322168853148365689 * 10985158946862595141809230082741269717527531276094636557140323600215596664639582826505806932113813 := rfl
  have hBridge23 : ((q11EdgeS002G005082P05LogY ^ 2) * q11EdgeS002G005082P05LogH1) = N3.frac (7748535908754765412802985389808169550811869548910069882318117391658797698124305618439321758992311885518409359335225775) (3897845517873420472208786857634236363759947312548345217139920055014296068322044681671007771335539924821507650531092162157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3897845517873420472208786857634236363759947312548345217139920055014296068322044681671007771335539924821507650531092162157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3897845517873420472208786857634236363759947312548345217139920055014296068322044681671007771335539924821507650531092162157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3897845517873420472208786857634236363759947312548345217139920055014296068322044681671007771335539924821507650531092162157 + (7748535908754765412802985389808169550811869548910069882318117391658797698124305618439321758992311885518409359335225775 : Int) * 1) * (3897845517873420472208786857634236363759947312548345217139920055014296068322044681671007771335539924821507650531092162157 : Int) = (3905594053782175237621589843024044533310759182097255287022238172405954866020168987289447093094532236707026059890427387932 : Int) * 1 * 3897845517873420472208786857634236363759947312548345217139920055014296068322044681671007771335539924821507650531092162157 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082P05LogY ^ 2) * q11EdgeS002G005082P05LogH1)) = N3.frac (3905594053782175237621589843024044533310759182097255287022238172405954866020168987289447093094532236707026059890427387932) (3897845517873420472208786857634236363759947312548345217139920055014296068322044681671007771335539924821507650531092162157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3897845517873420472208786857634236363759947312548345217139920055014296068322044681671007771335539924821507650531092162157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3897845517873420472208786857634236363759947312548345217139920055014296068322044681671007771335539924821507650531092162157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3905594053782175237621589843024044533310759182097255287022238172405954866020168987289447093094532236707026059890427387932 : Int) * 3897845517873420472208786857634236363759947312548345217139920055014296068322044681671007771335539924821507650531092162157 = (3905594053782175237621589843024044533310759182097255287022238172405954866020168987289447093094532236707026059890427387932 : Int) * 3897845517873420472208786857634236363759947312548345217139920055014296068322044681671007771335539924821507650531092162157 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082P05LogY ^ 2) * q11EdgeS002G005082P05LogH1)) = q11EdgeS002G005082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P05LogY ^ 2) 0 5 q11EdgeS002G005082P05LogH1 q11EdgeS002G005082P05LogH0 q11EdgeS002G005082P05LogH1_exact hBridge32
theorem q11EdgeS002G005082P05LogP0_exact : (q11EdgeS002G005082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G005082P05LogP0 := by
  have hBridge1 : q11EdgeS002G005082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G005082P05LogP1_exact : (q11EdgeS002G005082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G005082P05LogP1 := by
  have hBridge1 : q11EdgeS002G005082P05LogP1 = N3.frac (2108542093550739420025) (354828322168853148365689) := rfl
  have hBridge2 : q11EdgeS002G005082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082P05LogY = N3.frac (45918864245) (595674678133) := rfl
  have hInt4 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45918864245 : Int) * (45918864245 : Int) * (354828322168853148365689 : Int) = (2108542093550739420025 : Int) * 595674678133 * 595674678133 := rfl
  have hBridge8 : (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) = N3.frac (2108542093550739420025) (354828322168853148365689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P05LogY ^ 2) = (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) := pow_two q11EdgeS002G005082P05LogY
  have hBridge10 : (q11EdgeS002G005082P05LogY ^ 2) = N3.frac (2108542093550739420025) (354828322168853148365689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2108542093550739420025 : Int) * (354828322168853148365689 : Int) = (2108542093550739420025 : Int) * 1 * 354828322168853148365689 := rfl
  have hBridge15 : (q11EdgeS002G005082P05LogP0 * (q11EdgeS002G005082P05LogY ^ 2)) = N3.frac (2108542093550739420025) (354828322168853148365689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2108542093550739420025 : Int) * 354828322168853148365689 = (2108542093550739420025 : Int) * 354828322168853148365689 := rfl
  have hBridge19 : (q11EdgeS002G005082P05LogP0 * (q11EdgeS002G005082P05LogY ^ 2)) = q11EdgeS002G005082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P05LogY ^ 2) 0 q11EdgeS002G005082P05LogP0 q11EdgeS002G005082P05LogP1 q11EdgeS002G005082P05LogP0_exact hBridge19
theorem q11EdgeS002G005082P05LogP2_exact : (q11EdgeS002G005082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G005082P05LogP2 := by
  have hBridge1 : q11EdgeS002G005082P05LogP2 = N3.frac (4445949760275335148097553133419473371000625) (125903138213163442626540326200721381811672444721) := rfl
  have hBridge2 : q11EdgeS002G005082P05LogP1 = N3.frac (2108542093550739420025) (354828322168853148365689) := rfl
  have hBridge3 : q11EdgeS002G005082P05LogY = N3.frac (45918864245) (595674678133) := rfl
  have hInt4 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45918864245 : Int) * (45918864245 : Int) * (354828322168853148365689 : Int) = (2108542093550739420025 : Int) * 595674678133 * 595674678133 := rfl
  have hBridge8 : (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) = N3.frac (2108542093550739420025) (354828322168853148365689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P05LogY ^ 2) = (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) := pow_two q11EdgeS002G005082P05LogY
  have hBridge10 : (q11EdgeS002G005082P05LogY ^ 2) = N3.frac (2108542093550739420025) (354828322168853148365689) := hBridge9.trans hBridge8
  have hInt11 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (125903138213163442626540326200721381811672444721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2108542093550739420025 : Int) * (2108542093550739420025 : Int) * (125903138213163442626540326200721381811672444721 : Int) = (4445949760275335148097553133419473371000625 : Int) * 354828322168853148365689 * 354828322168853148365689 := rfl
  have hBridge15 : (q11EdgeS002G005082P05LogP1 * (q11EdgeS002G005082P05LogY ^ 2)) = N3.frac (4445949760275335148097553133419473371000625) (125903138213163442626540326200721381811672444721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (125903138213163442626540326200721381811672444721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (125903138213163442626540326200721381811672444721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4445949760275335148097553133419473371000625 : Int) * 125903138213163442626540326200721381811672444721 = (4445949760275335148097553133419473371000625 : Int) * 125903138213163442626540326200721381811672444721 := rfl
  have hBridge19 : (q11EdgeS002G005082P05LogP1 * (q11EdgeS002G005082P05LogY ^ 2)) = q11EdgeS002G005082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P05LogY ^ 2) 1 q11EdgeS002G005082P05LogP1 q11EdgeS002G005082P05LogP2 q11EdgeS002G005082P05LogP1_exact hBridge19
theorem q11EdgeS002G005082P05LogP3_exact : (q11EdgeS002G005082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G005082P05LogP3 := by
  have hBridge1 : q11EdgeS002G005082P05LogP3 = N3.frac (9374472215352363221880405515894748523468485551193940866412515625) (44673999287970003935331711647176851696352644111816624991325516345577769) := rfl
  have hBridge2 : q11EdgeS002G005082P05LogP2 = N3.frac (4445949760275335148097553133419473371000625) (125903138213163442626540326200721381811672444721) := rfl
  have hBridge3 : q11EdgeS002G005082P05LogY = N3.frac (45918864245) (595674678133) := rfl
  have hInt4 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45918864245 : Int) * (45918864245 : Int) * (354828322168853148365689 : Int) = (2108542093550739420025 : Int) * 595674678133 * 595674678133 := rfl
  have hBridge8 : (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) = N3.frac (2108542093550739420025) (354828322168853148365689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P05LogY ^ 2) = (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) := pow_two q11EdgeS002G005082P05LogY
  have hBridge10 : (q11EdgeS002G005082P05LogY ^ 2) = N3.frac (2108542093550739420025) (354828322168853148365689) := hBridge9.trans hBridge8
  have hInt11 : (125903138213163442626540326200721381811672444721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44673999287970003935331711647176851696352644111816624991325516345577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4445949760275335148097553133419473371000625 : Int) * (2108542093550739420025 : Int) * (44673999287970003935331711647176851696352644111816624991325516345577769 : Int) = (9374472215352363221880405515894748523468485551193940866412515625 : Int) * 125903138213163442626540326200721381811672444721 * 354828322168853148365689 := rfl
  have hBridge15 : (q11EdgeS002G005082P05LogP2 * (q11EdgeS002G005082P05LogY ^ 2)) = N3.frac (9374472215352363221880405515894748523468485551193940866412515625) (44673999287970003935331711647176851696352644111816624991325516345577769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44673999287970003935331711647176851696352644111816624991325516345577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44673999287970003935331711647176851696352644111816624991325516345577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9374472215352363221880405515894748523468485551193940866412515625 : Int) * 44673999287970003935331711647176851696352644111816624991325516345577769 = (9374472215352363221880405515894748523468485551193940866412515625 : Int) * 44673999287970003935331711647176851696352644111816624991325516345577769 := rfl
  have hBridge19 : (q11EdgeS002G005082P05LogP2 * (q11EdgeS002G005082P05LogY ^ 2)) = q11EdgeS002G005082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P05LogY ^ 2) 2 q11EdgeS002G005082P05LogP2 q11EdgeS002G005082P05LogP3 q11EdgeS002G005082P05LogP2_exact hBridge19
theorem q11EdgeS002G005082P05LogP4_exact : (q11EdgeS002G005082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G005082P05LogP4 := by
  have hBridge1 : q11EdgeS002G005082P05LogP4 = N3.frac (19766469270892310071283571064005012743118584864412989557213322536394877982713750390625) (15851600211922936712567431576827229029621257252661813213766700721811827798902716921364800767841) := rfl
  have hBridge2 : q11EdgeS002G005082P05LogP3 = N3.frac (9374472215352363221880405515894748523468485551193940866412515625) (44673999287970003935331711647176851696352644111816624991325516345577769) := rfl
  have hBridge3 : q11EdgeS002G005082P05LogY = N3.frac (45918864245) (595674678133) := rfl
  have hInt4 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45918864245 : Int) * (45918864245 : Int) * (354828322168853148365689 : Int) = (2108542093550739420025 : Int) * 595674678133 * 595674678133 := rfl
  have hBridge8 : (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) = N3.frac (2108542093550739420025) (354828322168853148365689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P05LogY ^ 2) = (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) := pow_two q11EdgeS002G005082P05LogY
  have hBridge10 : (q11EdgeS002G005082P05LogY ^ 2) = N3.frac (2108542093550739420025) (354828322168853148365689) := hBridge9.trans hBridge8
  have hInt11 : (44673999287970003935331711647176851696352644111816624991325516345577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15851600211922936712567431576827229029621257252661813213766700721811827798902716921364800767841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9374472215352363221880405515894748523468485551193940866412515625 : Int) * (2108542093550739420025 : Int) * (15851600211922936712567431576827229029621257252661813213766700721811827798902716921364800767841 : Int) = (19766469270892310071283571064005012743118584864412989557213322536394877982713750390625 : Int) * 44673999287970003935331711647176851696352644111816624991325516345577769 * 354828322168853148365689 := rfl
  have hBridge15 : (q11EdgeS002G005082P05LogP3 * (q11EdgeS002G005082P05LogY ^ 2)) = N3.frac (19766469270892310071283571064005012743118584864412989557213322536394877982713750390625) (15851600211922936712567431576827229029621257252661813213766700721811827798902716921364800767841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15851600211922936712567431576827229029621257252661813213766700721811827798902716921364800767841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15851600211922936712567431576827229029621257252661813213766700721811827798902716921364800767841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19766469270892310071283571064005012743118584864412989557213322536394877982713750390625 : Int) * 15851600211922936712567431576827229029621257252661813213766700721811827798902716921364800767841 = (19766469270892310071283571064005012743118584864412989557213322536394877982713750390625 : Int) * 15851600211922936712567431576827229029621257252661813213766700721811827798902716921364800767841 := rfl
  have hBridge19 : (q11EdgeS002G005082P05LogP3 * (q11EdgeS002G005082P05LogY ^ 2)) = q11EdgeS002G005082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P05LogY ^ 2) 3 q11EdgeS002G005082P05LogP3 q11EdgeS002G005082P05LogP4 q11EdgeS002G005082P05LogP3_exact hBridge19
theorem q11EdgeS002G005082P05LogP5_exact : (q11EdgeS002G005082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G005082P05LogP5 := by
  have hBridge1 : q11EdgeS002G005082P05LogP5 = N3.frac (41678432498553629277502455590702546866967925149045349955379275479190171505048246123108417943850429697265625) (5624596706888052629449908885475088547994151966159228307561212200597829824418534894186158400195584307101742641459007449) := rfl
  have hBridge2 : q11EdgeS002G005082P05LogP4 = N3.frac (19766469270892310071283571064005012743118584864412989557213322536394877982713750390625) (15851600211922936712567431576827229029621257252661813213766700721811827798902716921364800767841) := rfl
  have hBridge3 : q11EdgeS002G005082P05LogY = N3.frac (45918864245) (595674678133) := rfl
  have hInt4 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45918864245 : Int) * (45918864245 : Int) * (354828322168853148365689 : Int) = (2108542093550739420025 : Int) * 595674678133 * 595674678133 := rfl
  have hBridge8 : (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) = N3.frac (2108542093550739420025) (354828322168853148365689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P05LogY ^ 2) = (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) := pow_two q11EdgeS002G005082P05LogY
  have hBridge10 : (q11EdgeS002G005082P05LogY ^ 2) = N3.frac (2108542093550739420025) (354828322168853148365689) := hBridge9.trans hBridge8
  have hInt11 : (15851600211922936712567431576827229029621257252661813213766700721811827798902716921364800767841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5624596706888052629449908885475088547994151966159228307561212200597829824418534894186158400195584307101742641459007449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19766469270892310071283571064005012743118584864412989557213322536394877982713750390625 : Int) * (2108542093550739420025 : Int) * (5624596706888052629449908885475088547994151966159228307561212200597829824418534894186158400195584307101742641459007449 : Int) = (41678432498553629277502455590702546866967925149045349955379275479190171505048246123108417943850429697265625 : Int) * 15851600211922936712567431576827229029621257252661813213766700721811827798902716921364800767841 * 354828322168853148365689 := rfl
  have hBridge15 : (q11EdgeS002G005082P05LogP4 * (q11EdgeS002G005082P05LogY ^ 2)) = N3.frac (41678432498553629277502455590702546866967925149045349955379275479190171505048246123108417943850429697265625) (5624596706888052629449908885475088547994151966159228307561212200597829824418534894186158400195584307101742641459007449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5624596706888052629449908885475088547994151966159228307561212200597829824418534894186158400195584307101742641459007449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5624596706888052629449908885475088547994151966159228307561212200597829824418534894186158400195584307101742641459007449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41678432498553629277502455590702546866967925149045349955379275479190171505048246123108417943850429697265625 : Int) * 5624596706888052629449908885475088547994151966159228307561212200597829824418534894186158400195584307101742641459007449 = (41678432498553629277502455590702546866967925149045349955379275479190171505048246123108417943850429697265625 : Int) * 5624596706888052629449908885475088547994151966159228307561212200597829824418534894186158400195584307101742641459007449 := rfl
  have hBridge19 : (q11EdgeS002G005082P05LogP4 * (q11EdgeS002G005082P05LogY ^ 2)) = q11EdgeS002G005082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P05LogY ^ 2) 4 q11EdgeS002G005082P05LogP4 q11EdgeS002G005082P05LogP5 q11EdgeS002G005082P05LogP4_exact hBridge19
theorem q11EdgeS002G005082P05LogP6_exact : (q11EdgeS002G005082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G005082P05LogP6 := by
  have hBridge1 : q11EdgeS002G005082P05LogP6 = N3.frac (87880729316413444691335642963510061683843980901439715073695721844563963976597287957768711666729326361413305981272231640869140625) (1995766212381544418600733068103495543922729315293341066290653444759280276770686538448298817860573002318154329907398275890088463531602427017361) := rfl
  have hBridge2 : q11EdgeS002G005082P05LogP5 = N3.frac (41678432498553629277502455590702546866967925149045349955379275479190171505048246123108417943850429697265625) (5624596706888052629449908885475088547994151966159228307561212200597829824418534894186158400195584307101742641459007449) := rfl
  have hBridge3 : q11EdgeS002G005082P05LogY = N3.frac (45918864245) (595674678133) := rfl
  have hInt4 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45918864245 : Int) * (45918864245 : Int) * (354828322168853148365689 : Int) = (2108542093550739420025 : Int) * 595674678133 * 595674678133 := rfl
  have hBridge8 : (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) = N3.frac (2108542093550739420025) (354828322168853148365689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P05LogY ^ 2) = (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) := pow_two q11EdgeS002G005082P05LogY
  have hBridge10 : (q11EdgeS002G005082P05LogY ^ 2) = N3.frac (2108542093550739420025) (354828322168853148365689) := hBridge9.trans hBridge8
  have hInt11 : (5624596706888052629449908885475088547994151966159228307561212200597829824418534894186158400195584307101742641459007449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1995766212381544418600733068103495543922729315293341066290653444759280276770686538448298817860573002318154329907398275890088463531602427017361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41678432498553629277502455590702546866967925149045349955379275479190171505048246123108417943850429697265625 : Int) * (2108542093550739420025 : Int) * (1995766212381544418600733068103495543922729315293341066290653444759280276770686538448298817860573002318154329907398275890088463531602427017361 : Int) = (87880729316413444691335642963510061683843980901439715073695721844563963976597287957768711666729326361413305981272231640869140625 : Int) * 5624596706888052629449908885475088547994151966159228307561212200597829824418534894186158400195584307101742641459007449 * 354828322168853148365689 := rfl
  have hBridge15 : (q11EdgeS002G005082P05LogP5 * (q11EdgeS002G005082P05LogY ^ 2)) = N3.frac (87880729316413444691335642963510061683843980901439715073695721844563963976597287957768711666729326361413305981272231640869140625) (1995766212381544418600733068103495543922729315293341066290653444759280276770686538448298817860573002318154329907398275890088463531602427017361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1995766212381544418600733068103495543922729315293341066290653444759280276770686538448298817860573002318154329907398275890088463531602427017361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1995766212381544418600733068103495543922729315293341066290653444759280276770686538448298817860573002318154329907398275890088463531602427017361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87880729316413444691335642963510061683843980901439715073695721844563963976597287957768711666729326361413305981272231640869140625 : Int) * 1995766212381544418600733068103495543922729315293341066290653444759280276770686538448298817860573002318154329907398275890088463531602427017361 = (87880729316413444691335642963510061683843980901439715073695721844563963976597287957768711666729326361413305981272231640869140625 : Int) * 1995766212381544418600733068103495543922729315293341066290653444759280276770686538448298817860573002318154329907398275890088463531602427017361 := rfl
  have hBridge19 : (q11EdgeS002G005082P05LogP5 * (q11EdgeS002G005082P05LogY ^ 2)) = q11EdgeS002G005082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P05LogY ^ 2) 5 q11EdgeS002G005082P05LogP5 q11EdgeS002G005082P05LogP6 q11EdgeS002G005082P05LogP5_exact hBridge19
def q11EdgeS002G005082P05LogPositive : QI := ⟨((116497100759 : Rat) / 137438953472), ((465988403037 : Rat) / 549755813888)⟩
theorem q11EdgeS002G005082P05LogPositive_exact : logPos q11EdgeS002G005082P05LogArgument q11EdgeS002G005082P05LogK = q11EdgeS002G005082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G005082P05LogArgument q11EdgeS002G005082P05LogK q11EdgeS002G005082P05LogDown q11EdgeS002G005082P05LogUp q11EdgeS002G005082P05LogY q11EdgeS002G005082P05LogH0 q11EdgeS002G005082P05LogP6 q11EdgeS002G005082P05LogPositive
    q11EdgeS002G005082P05LogDown_exact q11EdgeS002G005082P05LogUp_exact q11EdgeS002G005082P05LogY_exact q11EdgeS002G005082P05LogH0_exact q11EdgeS002G005082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P05LogDown = N3.frac (320796771189) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G005082P05LogUp = N3.frac (1283187084757) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G005082P05LogY = N3.frac (45918864245) (595674678133) := rfl
  have hBridge7 : q11EdgeS002G005082P05LogH0 = N3.frac (3905594053782175237621589843024044533310759182097255287022238172405954866020168987289447093094532236707026059890427387932) (3897845517873420472208786857634236363759947312548345217139920055014296068322044681671007771335539924821507650531092162157) := rfl
  have hBridge8 : q11EdgeS002G005082P05LogP6 = N3.frac (87880729316413444691335642963510061683843980901439715073695721844563963976597287957768711666729326361413305981272231640869140625) (1995766212381544418600733068103495543922729315293341066290653444759280276770686538448298817860573002318154329907398275890088463531602427017361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (320796771189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320796771188 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G005082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (595674678133 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595674678132 rfl
  have hInt15 : (0 : Int) * 595674678133 ≤ (45918864245 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45918864245 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G005082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3897845517873420472208786857634236363759947312548345217139920055014296068322044681671007771335539924821507650531092162157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2321847874271406438418741982995674239823950921079273889221591873595992463211301343142821998788039408261822587205905370201830018012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45918864245 : Int) * (3905594053782175237621589843024044533310759182097255287022238172405954866020168987289447093094532236707026059890427387932 : Int) * (2321847874271406438418741982995674239823950921079273889221591873595992463211301343142821998788039408261822587205905370201830018012881 : Int) = (179340443151702933537146400682891961195931131280611099911882664934765946522377303159303251588917702729126135481785774801479459291340 : Int) * 595674678133 * 3897845517873420472208786857634236363759947312548345217139920055014296068322044681671007771335539924821507650531092162157 := rfl
  have hBridge21 : (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogH0) = N3.frac (179340443151702933537146400682891961195931131280611099911882664934765946522377303159303251588917702729126135481785774801479459291340) (2321847874271406438418741982995674239823950921079273889221591873595992463211301343142821998788039408261822587205905370201830018012881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2321847874271406438418741982995674239823950921079273889221591873595992463211301343142821998788039408261822587205905370201830018012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2321847874271406438418741982995674239823950921079273889221591873595992463211301343142821998788039408261822587205905370201830018012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (179340443151702933537146400682891961195931131280611099911882664934765946522377303159303251588917702729126135481785774801479459291340 : Int) * (2321847874271406438418741982995674239823950921079273889221591873595992463211301343142821998788039408261822587205905370201830018012881 : Int) = (358680886303405867074292801365783922391862262561222199823765329869531893044754606318606503177835405458252270963571549602958918582680 : Int) * 1 * 2321847874271406438418741982995674239823950921079273889221591873595992463211301343142821998788039408261822587205905370201830018012881 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogH0)) = N3.frac (358680886303405867074292801365783922391862262561222199823765329869531893044754606318606503177835405458252270963571549602958918582680) (2321847874271406438418741982995674239823950921079273889221591873595992463211301343142821998788039408261822587205905370201830018012881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1995766212381544418600733068103495543922729315293341066290653444759280276770686538448298817860573002318154329907398275890088463531602427017361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1188827396189092990939434288580399276858371549110244414140876006933231974530113860439626327590501214826816043330209763686267579599083784187288136878067013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45918864245 : Int) * (87880729316413444691335642963510061683843980901439715073695721844563963976597287957768711666729326361413305981272231640869140625 : Int) * (1188827396189092990939434288580399276858371549110244414140876006933231974530113860439626327590501214826816043330209763686267579599083784187288136878067013 : Int) = (4035383279231980617074257316971208011152007868773583001520514021817813653060441222767954764133091620350037403690686117105263662169189453125 : Int) * 595674678133 * 1995766212381544418600733068103495543922729315293341066290653444759280276770686538448298817860573002318154329907398275890088463531602427017361 := rfl
  have hBridge31 : (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogP6) = N3.frac (4035383279231980617074257316971208011152007868773583001520514021817813653060441222767954764133091620350037403690686117105263662169189453125) (1188827396189092990939434288580399276858371549110244414140876006933231974530113860439626327590501214826816043330209763686267579599083784187288136878067013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (595674678133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (45918864245 : Int) * (45918864245 : Int) * (354828322168853148365689 : Int) = (2108542093550739420025 : Int) * 595674678133 * 595674678133 := rfl
  have hBridge36 : (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) = N3.frac (2108542093550739420025) (354828322168853148365689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G005082P05LogY ^ 2) = (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogY) := pow_two q11EdgeS002G005082P05LogY
  have hBridge38 : (q11EdgeS002G005082P05LogY ^ 2) = N3.frac (2108542093550739420025) (354828322168853148365689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 354828322168853148365689 - (2108542093550739420025 : Int) * 1) * (354828322168853148365689 : Int) = (352719780075302408945664 : Int) * 1 * 354828322168853148365689 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G005082P05LogY ^ 2)) = N3.frac (352719780075302408945664) (354828322168853148365689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1188827396189092990939434288580399276858371549110244414140876006933231974530113860439626327590501214826816043330209763686267579599083784187288136878067013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (354828322168853148365689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1181762873854716994787371311188496739759685065027147378825322169532449996186732485496368982213879342711928307447619900632483262416614669344555117563609088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (352719780075302408945664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4035383279231980617074257316971208011152007868773583001520514021817813653060441222767954764133091620350037403690686117105263662169189453125 : Int) * 354828322168853148365689 * (1181762873854716994787371311188496739759685065027147378825322169532449996186732485496368982213879342711928307447619900632483262416614669344555117563609088 : Int) = (4035383279231980617074257316971208011152007868773583001520514021817813653060441222767954764133091620350037403690686117105263662169189453125 : Int) * 1188827396189092990939434288580399276858371549110244414140876006933231974530113860439626327590501214826816043330209763686267579599083784187288136878067013 * (352719780075302408945664 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogP6) / ((1 : Rat) - (q11EdgeS002G005082P05LogY ^ 2))) = N3.frac (4035383279231980617074257316971208011152007868773583001520514021817813653060441222767954764133091620350037403690686117105263662169189453125) (1181762873854716994787371311188496739759685065027147378825322169532449996186732485496368982213879342711928307447619900632483262416614669344555117563609088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1181762873854716994787371311188496739759685065027147378825322169532449996186732485496368982213879342711928307447619900632483262416614669344555117563609088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (590881436927358497393685655594248369879842532513573689412661084766224998093366242748184491106939671355964153723809950316241631208307334672277558781804544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (4035383279231980617074257316971208011152007868773583001520514021817813653060441222767954764133091620350037403690686117105263662169189453125 : Int) * (590881436927358497393685655594248369879842532513573689412661084766224998093366242748184491106939671355964153723809950316241631208307334672277558781804544 : Int) = (4035383279231980617074257316971208011152007868773583001520514021817813653060441222767954764133091620350037403690686117105263662169189453125 : Int) * 1 * 1181762873854716994787371311188496739759685065027147378825322169532449996186732485496368982213879342711928307447619900632483262416614669344555117563609088 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogP6) / ((1 : Rat) - (q11EdgeS002G005082P05LogY ^ 2)))) = N3.frac (4035383279231980617074257316971208011152007868773583001520514021817813653060441222767954764133091620350037403690686117105263662169189453125) (590881436927358497393685655594248369879842532513573689412661084766224998093366242748184491106939671355964153723809950316241631208307334672277558781804544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G005082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G005082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G005082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G005082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1283187084757 : Int) * 274877906944 - (320796771189 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G005082P05LogUp - q11EdgeS002G005082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1283187084756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (320796771189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1283187084756 : Int) = (1 : Int) * 1099511627776 * (320796771189 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G005082P05LogUp - q11EdgeS002G005082P05LogDown) / q11EdgeS002G005082P05LogDown) = N3.frac (1) (1283187084756) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2321847874271406438418741982995674239823950921079273889221591873595992463211301343142821998788039408261822587205905370201830018012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (590881436927358497393685655594248369879842532513573689412661084766224998093366242748184491106939671355964153723809950316241631208307334672277558781804544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (136493611930219812897941386442271373442243625010635522254324710580997974559567602074830617445703064083227719510200098523051816809118994309296116078596849664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((358680886303405867074292801365783922391862262561222199823765329869531893044754606318606503177835405458252270963571549602958918582680 : Int) * 590881436927358497393685655594248369879842532513573689412661084766224998093366242748184491106939671355964153723809950316241631208307334672277558781804544 - (4035383279231980617074257316971208011152007868773583001520514021817813653060441222767954764133091620350037403690686117105263662169189453125 : Int) * 2321847874271406438418741982995674239823950921079273889221591873595992463211301343142821998788039408261822587205905370201830018012881) * (136493611930219812897941386442271373442243625010635522254324710580997974559567602074830617445703064083227719510200098523051816809118994309296116078596849664 : Int) = (21085640555691045404223511180905651405634442470193018221669123244941824320921071614961972610846425604595301702268803363445222559075278315508087896571578045 : Int) * 2321847874271406438418741982995674239823950921079273889221591873595992463211301343142821998788039408261822587205905370201830018012881 * 590881436927358497393685655594248369879842532513573689412661084766224998093366242748184491106939671355964153723809950316241631208307334672277558781804544 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogP6) / ((1 : Rat) - (q11EdgeS002G005082P05LogY ^ 2))))) = N3.frac (21085640555691045404223511180905651405634442470193018221669123244941824320921071614961972610846425604595301702268803363445222559075278315508087896571578045) (136493611930219812897941386442271373442243625010635522254324710580997974559567602074830617445703064083227719510200098523051816809118994309296116078596849664) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G005082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (136493611930219812897941386442271373442243625010635522254324710580997974559567602074830617445703064083227719510200098523051816809118994309296116078596849664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (65085226025686174820872014256606756898042500024144898535883288660525309829505730664649304125644237557996616129970597516561420826491830019615228690432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((21085640555691045404223511180905651405634442470193018221669123244941824320921071614961972610846425604595301702268803363445222559075278315508087896571578045 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 136493611930219812897941386442271373442243625010635522254324710580997974559567602074830617445703064083227719510200098523051816809118994309296116078596849664) * (65085226025686174820872014256606756898042500024144898535883288660525309829505730664649304125644237557996616129970597516561420826491830019615228690432000000000000000000000 : Int) = (55168057837279426221976312038716279876518305315824109776190551096432672217017641886663598686463388855334873768702939859214323153146191490048825949237021762653259847788769 : Int) * 136493611930219812897941386442271373442243625010635522254324710580997974559567602074830617445703064083227719510200098523051816809118994309296116078596849664 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogP6) / ((1 : Rat) - (q11EdgeS002G005082P05LogY ^ 2))))) + ((q11EdgeS002G005082P05LogK : Rat) * L2.lo)) = N3.frac (55168057837279426221976312038716279876518305315824109776190551096432672217017641886663598686463388855334873768702939859214323153146191490048825949237021762653259847788769) (65085226025686174820872014256606756898042500024144898535883288660525309829505730664649304125644237557996616129970597516561420826491830019615228690432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2321847874271406438418741982995674239823950921079273889221591873595992463211301343142821998788039408261822587205905370201830018012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (590881436927358497393685655594248369879842532513573689412661084766224998093366242748184491106939671355964153723809950316241631208307334672277558781804544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (136493611930219812897941386442271373442243625010635522254324710580997974559567602074830617445703064083227719510200098523051816809118994309296116078596849664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((358680886303405867074292801365783922391862262561222199823765329869531893044754606318606503177835405458252270963571549602958918582680 : Int) * 590881436927358497393685655594248369879842532513573689412661084766224998093366242748184491106939671355964153723809950316241631208307334672277558781804544 + (4035383279231980617074257316971208011152007868773583001520514021817813653060441222767954764133091620350037403690686117105263662169189453125 : Int) * 2321847874271406438418741982995674239823950921079273889221591873595992463211301343142821998788039408261822587205905370201830018012881) * (136493611930219812897941386442271373442243625010635522254324710580997974559567602074830617445703064083227719510200098523051816809118994309296116078596849664 : Int) = (21085640555692909751298516355950739712514883168294170449304496640288526798399151444869686534691344399696331190597405080725727656061380947320010062098921795 : Int) * 2321847874271406438418741982995674239823950921079273889221591873595992463211301343142821998788039408261822587205905370201830018012881 * 590881436927358497393685655594248369879842532513573689412661084766224998093366242748184491106939671355964153723809950316241631208307334672277558781804544 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogP6) / ((1 : Rat) - (q11EdgeS002G005082P05LogY ^ 2))))) = N3.frac (21085640555692909751298516355950739712514883168294170449304496640288526798399151444869686534691344399696331190597405080725727656061380947320010062098921795) (136493611930219812897941386442271373442243625010635522254324710580997974559567602074830617445703064083227719510200098523051816809118994309296116078596849664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (136493611930219812897941386442271373442243625010635522254324710580997974559567602074830617445703064083227719510200098523051816809118994309296116078596849664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1283187084756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (136493611930219812897941386442271373442243625010635522254324710580997974559567602074830617445703064083227719510200098523051816809118994309296116078596849664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((21085640555692909751298516355950739712514883168294170449304496640288526798399151444869686534691344399696331190597405080725727656061380947320010062098921795 : Int) * 1283187084756 + (1 : Int) * 136493611930219812897941386442271373442243625010635522254324710580997974559567602074830617445703064083227719510200098523051816809118994309296116078596849664) * (136493611930219812897941386442271373442243625010635522254324710580997974559567602074830617445703064083227719510200098523051816809118994309296116078596849664 : Int) = (21085640555799280531952199667747351283399454997302314769342305262983283747670129082695340107026270206010400320138138096378031352947649031018318486650812739 : Int) * 136493611930219812897941386442271373442243625010635522254324710580997974559567602074830617445703064083227719510200098523051816809118994309296116078596849664 * 1283187084756 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogP6) / ((1 : Rat) - (q11EdgeS002G005082P05LogY ^ 2))))) + ((q11EdgeS002G005082P05LogUp - q11EdgeS002G005082P05LogDown) / q11EdgeS002G005082P05LogDown)) = N3.frac (21085640555799280531952199667747351283399454997302314769342305262983283747670129082695340107026270206010400320138138096378031352947649031018318486650812739) (136493611930219812897941386442271373442243625010635522254324710580997974559567602074830617445703064083227719510200098523051816809118994309296116078596849664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G005082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (136493611930219812897941386442271373442243625010635522254324710580997974559567602074830617445703064083227719510200098523051816809118994309296116078596849664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (65085226025686174820872014256606756898042500024144898535883288660525309829505730664649304125644237557996616129970597516561420826491830019615228690432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((21085640555799280531952199667747351283399454997302314769342305262983283747670129082695340107026270206010400320138138096378031352947649031018318486650812739 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 136493611930219812897941386442271373442243625010635522254324710580997974559567602074830617445703064083227719510200098523051816809118994309296116078596849664) * (65085226025686174820872014256606756898042500024144898535883288660525309829505730664649304125644237557996616129970597516561420826491830019615228690432000000000000000000000 : Int) = (55168057837331036752765297338194772465831313583012929623829361084002526452191526363475181953074207815281472410725567592929397937130647940527037546149574447584679275697951 : Int) * 136493611930219812897941386442271373442243625010635522254324710580997974559567602074830617445703064083227719510200098523051816809118994309296116078596849664 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogP6) / ((1 : Rat) - (q11EdgeS002G005082P05LogY ^ 2))))) + ((q11EdgeS002G005082P05LogUp - q11EdgeS002G005082P05LogDown) / q11EdgeS002G005082P05LogDown)) + ((q11EdgeS002G005082P05LogK : Rat) * L2.hi)) = N3.frac (55168057837331036752765297338194772465831313583012929623829361084002526452191526363475181953074207815281472410725567592929397937130647940527037546149574447584679275697951) (65085226025686174820872014256606756898042500024144898535883288660525309829505730664649304125644237557996616129970597516561420826491830019615228690432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (65085226025686174820872014256606756898042500024144898535883288660525309829505730664649304125644237557996616129970597516561420826491830019615228690432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (931976806072 : Int) * 65085226025686174820872014256606756898042500024144898535883288660525309829505730664649304125644237557996616129970597516561420826491830019615228690432000000000000000000000 ≤ (55168057837279426221976312038716279876518305315824109776190551096432672217017641886663598686463388855334873768702939859214323153146191490048825949237021762653259847788769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14404618917146184640627302130030835846175290520371435193195655501540427654004920484087028305193275212218420047044616681695714635253579882631557594118459914931397401247744 rfl
  have hInt114 : (55168057837279426221976312038716279876518305315824109776190551096432672217017641886663598686463388855334873768702939859214323153146191490048825949237021762653259847788769 : Int) * 1099511627776 < ((931976806072 : Int)+1) * 65085226025686174820872014256606756898042500024144898535883288660525309829505730664649304125644237557996616129970597516561420826491830019615228690432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50680607108539990180244712126575921051867209503773463342687633158984882175500810180562275820450962345778196082925980834865706191238250136983671096313540085068602598752255 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogP6) / ((1 : Rat) - (q11EdgeS002G005082P05LogY ^ 2))))) + ((q11EdgeS002G005082P05LogK : Rat) * L2.lo))) = N3.frac (931976806072) 1099511627776 := root129_rdn_cert (931976806072 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (65085226025686174820872014256606756898042500024144898535883288660525309829505730664649304125644237557996616129970597516561420826491830019615228690432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((931976806074 : Int)-1) * 65085226025686174820872014256606756898042500024144898535883288660525309829505730664649304125644237557996616129970597516561420826491830019615228690432000000000000000000000 < (55168057837331036752765297338194772465831313583012929623829361084002526452191526363475181953074207815281472410725567592929397937130647940527037546149574447584679275697951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6065771609640602020687518651722860376257232721990816201809123464100353328581233742462669522877056579072340439017770693455580756643316405697507439990702021546782517886975 rfl
  have hInt118 : (55168057837331036752765297338194772465831313583012929623829361084002526452191526363475181953074207815281472410725567592929397937130647940527037546149574447584679275697951 : Int) * 1099511627776 ≤ (931976806074 : Int) * 65085226025686174820872014256606756898042500024144898535883288660525309829505730664649304125644237557996616129970597516561420826491830019615228690432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59019454416045572800184495604883896521785267302154082334074165196424956500924496922186634602767180978924275690952826823105840069848513613917721250441297978453217482113024 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogP6) / ((1 : Rat) - (q11EdgeS002G005082P05LogY ^ 2))))) + ((q11EdgeS002G005082P05LogUp - q11EdgeS002G005082P05LogDown) / q11EdgeS002G005082P05LogDown)) + ((q11EdgeS002G005082P05LogK : Rat) * L2.hi))) = N3.frac (931976806074) 1099511627776 := root129_rup_cert (931976806074 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G005082P05LogPositive.lo = N3.frac (116497100759) (137438953472) := rfl
  have hBridge121 : q11EdgeS002G005082P05LogPositive.hi = N3.frac (465988403037) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (931976806072 : Int) * 137438953472 = (116497100759 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogP6) / ((1 : Rat) - (q11EdgeS002G005082P05LogY ^ 2))))) + ((q11EdgeS002G005082P05LogK : Rat) * L2.lo))) = q11EdgeS002G005082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (931976806074 : Int) * 549755813888 = (465988403037 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082P05LogY * q11EdgeS002G005082P05LogP6) / ((1 : Rat) - (q11EdgeS002G005082P05LogY ^ 2))))) + ((q11EdgeS002G005082P05LogUp - q11EdgeS002G005082P05LogDown) / q11EdgeS002G005082P05LogDown)) + ((q11EdgeS002G005082P05LogK : Rat) * L2.hi))) = q11EdgeS002G005082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G005082P05LogValue : QI := ⟨((116497100759 : Rat) / 137438953472), ((465988403037 : Rat) / 549755813888)⟩
theorem q11EdgeS002G005082P05LogValue_exact : logI q11EdgeS002G005082P05LogArgument = q11EdgeS002G005082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G005082P05LogArgument q11EdgeS002G005082P05LogK q11EdgeS002G005082P05LogPositive q11EdgeS002G005082P05LogValue q11EdgeS002G005082P05LogK_exact q11EdgeS002G005082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P05LogArgument = N3.frac (23542801286615651991020449655005476749449) (10086441826195645596263098569012006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10086441826195645596263098569012006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10086441826195645596263098569012006249999 rfl
  have hInt7 : (0 : Int) * 10086441826195645596263098569012006250000 < (23542801286615651991020449655005476749449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23542801286615651991020449655005476749448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G005082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082P05LogPositive.lo = N3.frac (116497100759) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G005082P05LogPositive.hi = N3.frac (465988403037) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G005082P05LogValue.lo = N3.frac (116497100759) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G005082P05LogValue.hi = N3.frac (465988403037) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (116497100759 : Int) * 137438953472 = (116497100759 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G005082P05LogPositive.lo = q11EdgeS002G005082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (465988403037 : Int) * 549755813888 = (465988403037 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G005082P05LogPositive.hi = q11EdgeS002G005082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G005082P05AtanMagnitude : Rat := ((152697852643540823357 : Rat) / 15038852505000000000)
def q11EdgeS002G005082P05AtanReduced : Rat := ((15038852505000000000 : Rat) / 152697852643540823357)
def q11EdgeS002G005082P05AtanRatio : Rat := ((15038852505000000000 : Rat) / 152697852643540823357)
def q11EdgeS002G005082P05AtanDown : Rat := ((108288315201 : Rat) / 1099511627776)
def q11EdgeS002G005082P05AtanUp : Rat := ((54144157601 : Rat) / 549755813888)
def q11EdgeS002G005082P05AtanIndex : Nat := 0
theorem q11EdgeS002G005082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G005082P05AtanArgument = q11EdgeS002G005082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G005082P05AtanArgument = N3.frac (152697852643540823357) (15038852505000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15038852505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15038852504999999999 rfl
  have hInt5 : (0 : Int) * 15038852505000000000 ≤ (152697852643540823357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152697852643540823357 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G005082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G005082P05AtanMagnitude = N3.frac (152697852643540823357) (15038852505000000000) := rfl
  have hInt8 : (15038852505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15038852505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (152697852643540823357 : Int) * 15038852505000000000 = (152697852643540823357 : Int) * 15038852505000000000 := rfl
  have hBridge11 : q11EdgeS002G005082P05AtanArgument = q11EdgeS002G005082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G005082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G005082P05AtanMagnitude = q11EdgeS002G005082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G005082P05AtanMagnitude = N3.frac (152697852643540823357) (15038852505000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15038852505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15038852504999999999 rfl
  have hInt5 : (1 : Int) * 15038852505000000000 < (152697852643540823357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137659000138540823356 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G005082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15038852505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (152697852643540823357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (152697852643540823357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15038852505000000000 * (152697852643540823357 : Int) = (15038852505000000000 : Int) * 1 * (152697852643540823357 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G005082P05AtanMagnitude) = N3.frac (15038852505000000000) (152697852643540823357) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G005082P05AtanReduced = N3.frac (15038852505000000000) (152697852643540823357) := rfl
  have hInt14 : (152697852643540823357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (152697852643540823357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15038852505000000000 : Int) * 152697852643540823357 = (15038852505000000000 : Int) * 152697852643540823357 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G005082P05AtanMagnitude) = q11EdgeS002G005082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G005082P05AtanIndex_exact : atIdx q11EdgeS002G005082P05AtanReduced = q11EdgeS002G005082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G005082P05AtanReduced = N3.frac (15038852505000000000) (152697852643540823357) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (152697852643540823357 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152697852643540823356 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (15038852505000000000 : Int) * 8 < (1 : Int) * 152697852643540823357 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32387032603540823356 rfl
  have hBridge13 : q11EdgeS002G005082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G005082P05AtanIndex]
theorem q11EdgeS002G005082P05AtanRatio_exact : (q11EdgeS002G005082P05AtanReduced - (q11EdgeS002G005082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G005082P05AtanReduced * ((q11EdgeS002G005082P05AtanIndex : Rat) / 4)) = q11EdgeS002G005082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G005082P05AtanReduced = N3.frac (15038852505000000000) (152697852643540823357) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G005082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G005082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G005082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G005082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (152697852643540823357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (152697852643540823357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15038852505000000000 : Int) * 1 - (0 : Int) * 152697852643540823357) * (152697852643540823357 : Int) = (15038852505000000000 : Int) * 152697852643540823357 * 1 := rfl
  have hBridge16 : (q11EdgeS002G005082P05AtanReduced - ((q11EdgeS002G005082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (15038852505000000000) (152697852643540823357) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (152697852643540823357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15038852505000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 152697852643540823357 * 1 := rfl
  have hBridge22 : (q11EdgeS002G005082P05AtanReduced * ((q11EdgeS002G005082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G005082P05AtanReduced * ((q11EdgeS002G005082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (152697852643540823357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (152697852643540823357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (15038852505000000000 : Int) * 1 * (152697852643540823357 : Int) = (15038852505000000000 : Int) * 152697852643540823357 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082P05AtanReduced - ((q11EdgeS002G005082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082P05AtanReduced * ((q11EdgeS002G005082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15038852505000000000) (152697852643540823357) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G005082P05AtanRatio = N3.frac (15038852505000000000) (152697852643540823357) := rfl
  have hInt35 : (152697852643540823357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (152697852643540823357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (15038852505000000000 : Int) * 152697852643540823357 = (15038852505000000000 : Int) * 152697852643540823357 := rfl
  have hBridge38 : ((q11EdgeS002G005082P05AtanReduced - ((q11EdgeS002G005082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082P05AtanReduced * ((q11EdgeS002G005082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G005082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G005082P05AtanDown_exact : rdn q11EdgeS002G005082P05AtanRatio = q11EdgeS002G005082P05AtanDown := by
  have hBridge1 : q11EdgeS002G005082P05AtanRatio = N3.frac (15038852505000000000) (152697852643540823357) := rfl
  have hInt2 : 0 < (152697852643540823357 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (108288315201 : Int) * 152697852643540823357 ≤ (15038852505000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76125402486121050243 rfl
  have hInt4 : (15038852505000000000 : Int) * 1099511627776 < ((108288315201 : Int)+1) * 152697852643540823357 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76572450157419773113 rfl
  have hBridge5 : (rdn q11EdgeS002G005082P05AtanRatio) = N3.frac (108288315201) 1099511627776 := root129_rdn_cert (108288315201 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082P05AtanDown = N3.frac (108288315201) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108288315201 : Int) * 1099511627776 = (108288315201 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G005082P05AtanRatio) = q11EdgeS002G005082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G005082P05AtanUp_exact : rup q11EdgeS002G005082P05AtanRatio = q11EdgeS002G005082P05AtanUp := by
  have hBridge1 : q11EdgeS002G005082P05AtanRatio = N3.frac (15038852505000000000) (152697852643540823357) := rfl
  have hInt2 : 0 < (152697852643540823357 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((108288315202 : Int)-1) * 152697852643540823357 < (15038852505000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76125402486121050242 rfl
  have hInt4 : (15038852505000000000 : Int) * 1099511627776 ≤ (108288315202 : Int) * 152697852643540823357 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76572450157419773114 rfl
  have hBridge5 : (rup q11EdgeS002G005082P05AtanRatio) = N3.frac (108288315202) 1099511627776 := root129_rup_cert (108288315202 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082P05AtanUp = N3.frac (54144157601) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108288315202 : Int) * 549755813888 = (54144157601 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G005082P05AtanRatio) = q11EdgeS002G005082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G005082P05AtanH0 : Rat := ((90088215623306212920635767049774180259916440847634980774587429708108961762048502962304614417069537370661423799868414958647 : Rat) / (35 * 2 ^ 400))
def q11EdgeS002G005082P05AtanH1 : Rat := ((74327445856556176548350405401881305390779280598137742949131166848790599953544305040396285370622939 : Rat) / (105 * 2 ^ 320))
def q11EdgeS002G005082P05AtanH2 : Rat := ((12282880331729266503770798811975387193989481605146255323895287277790519607 : Rat) / (35 * 2 ^ 240))
def q11EdgeS002G005082P05AtanH3 : Rat := ((1450563132223215309324925490957332552104530907765 : Rat) / (7 * 2 ^ 160))
def q11EdgeS002G005082P05AtanH4 : Rat := ((1199331525716298252066757 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G005082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082P05AtanP1 : Rat := ((11726359209071127670401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G005082P05AtanP2 : Rat := ((137507500300167242906648025291114673291500801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G005082P05AtanP3 : Rat := ((1612462342461217001257527702912768420981440675792999075768155491201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G005082P05AtanP4 : Rat := ((18908312638800494398072180389614541130033011726574427215188338030753299809678862983641601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G005082P05AtanP5 : Rat := ((221725666039994172427798288488007607277031792378854870739061146128086162838956076391480878437810508250639952001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G005082P05AtanP6 : Rat := ((2600034805855515056248581252186191890288764090479142196791415759880919269630049980259087370261118216587680814897190136812249588422401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G005082P05AtanH6_exact : hsum (-q11EdgeS002G005082P05AtanDown ^ 2) 6 0 = q11EdgeS002G005082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G005082P05AtanDown = N3.frac (108288315201) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108288315201 : Int) * (108288315201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11726359209071127670401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P05AtanDown ^ 2) = (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) := pow_two q11EdgeS002G005082P05AtanDown
  have hBridge8 : (q11EdgeS002G005082P05AtanDown ^ 2) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P05AtanDown ^ 2)) = N3.frac (-11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G005082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G005082P05AtanH5_exact : hsum (-q11EdgeS002G005082P05AtanDown ^ 2) 5 1 = q11EdgeS002G005082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G005082P05AtanDown = N3.frac (108288315201) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108288315201 : Int) * (108288315201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11726359209071127670401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P05AtanDown ^ 2) = (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) := pow_two q11EdgeS002G005082P05AtanDown
  have hBridge8 : (q11EdgeS002G005082P05AtanDown ^ 2) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P05AtanDown ^ 2)) = N3.frac (-11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11726359209071127670401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P05AtanDown ^ 2)) * q11EdgeS002G005082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082P05AtanDown ^ 2)) * q11EdgeS002G005082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082P05AtanDown ^ 2)) * q11EdgeS002G005082P05AtanH6)) = q11EdgeS002G005082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P05AtanDown ^ 2) 5 0 q11EdgeS002G005082P05AtanH6 q11EdgeS002G005082P05AtanH5 q11EdgeS002G005082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cae0fd1eddcccab2 : q11EdgeS002G005082P05AtanH4 = N3.frac (1199331525716298252066757) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G005082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P05AtanH4_exact : hsum (-q11EdgeS002G005082P05AtanDown ^ 2) 4 2 = q11EdgeS002G005082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G005082P05AtanDown = N3.frac (108288315201) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108288315201 : Int) * (108288315201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11726359209071127670401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P05AtanDown ^ 2) = (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) := pow_two q11EdgeS002G005082P05AtanDown
  have hBridge8 : (q11EdgeS002G005082P05AtanDown ^ 2) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P05AtanDown ^ 2)) = N3.frac (-11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P05AtanH4 = N3.frac (1199331525716298252066757) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cae0fd1eddcccab2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-11726359209071127670401 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1066032655370102515491 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P05AtanDown ^ 2)) * q11EdgeS002G005082P05AtanH5) = N3.frac (-1066032655370102515491) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1066032655370102515491 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1199331525716298252066757 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082P05AtanDown ^ 2)) * q11EdgeS002G005082P05AtanH5)) = N3.frac (1199331525716298252066757) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1199331525716298252066757 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1199331525716298252066757 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082P05AtanDown ^ 2)) * q11EdgeS002G005082P05AtanH5)) = q11EdgeS002G005082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P05AtanDown ^ 2) 4 1 q11EdgeS002G005082P05AtanH5 q11EdgeS002G005082P05AtanH4 q11EdgeS002G005082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1623c632ca66f027 : q11EdgeS002G005082P05AtanH3 = N3.frac (1450563132223215309324925490957332552104530907765) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G005082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P05AtanH3_exact : hsum (-q11EdgeS002G005082P05AtanDown ^ 2) 3 3 = q11EdgeS002G005082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G005082P05AtanDown = N3.frac (108288315201) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108288315201 : Int) * (108288315201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11726359209071127670401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P05AtanDown ^ 2) = (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) := pow_two q11EdgeS002G005082P05AtanDown
  have hBridge8 : (q11EdgeS002G005082P05AtanDown ^ 2) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P05AtanDown ^ 2)) = N3.frac (-11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P05AtanH3 = N3.frac (1450563132223215309324925490957332552104530907765) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1623c632ca66f027
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P05AtanH4 = N3.frac (1199331525716298252066757) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cae0fd1eddcccab2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-11726359209071127670401 : Int) * (1199331525716298252066757 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-1562643586812515554108477394135781078771662173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P05AtanDown ^ 2)) * q11EdgeS002G005082P05AtanH4) = N3.frac (-1562643586812515554108477394135781078771662173) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-1562643586812515554108477394135781078771662173 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1450563132223215309324925490957332552104530907765 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082P05AtanDown ^ 2)) * q11EdgeS002G005082P05AtanH4)) = N3.frac (1450563132223215309324925490957332552104530907765) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1450563132223215309324925490957332552104530907765 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1450563132223215309324925490957332552104530907765 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082P05AtanDown ^ 2)) * q11EdgeS002G005082P05AtanH4)) = q11EdgeS002G005082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P05AtanDown ^ 2) 3 2 q11EdgeS002G005082P05AtanH4 q11EdgeS002G005082P05AtanH3 q11EdgeS002G005082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fae5d57846c6fed2 : q11EdgeS002G005082P05AtanH2 = N3.frac (12282880331729266503770798811975387193989481605146255323895287277790519607) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G005082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P05AtanH2_exact : hsum (-q11EdgeS002G005082P05AtanDown ^ 2) 2 4 = q11EdgeS002G005082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G005082P05AtanDown = N3.frac (108288315201) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108288315201 : Int) * (108288315201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11726359209071127670401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P05AtanDown ^ 2) = (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) := pow_two q11EdgeS002G005082P05AtanDown
  have hBridge8 : (q11EdgeS002G005082P05AtanDown ^ 2) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P05AtanDown ^ 2)) = N3.frac (-11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P05AtanH2 = N3.frac (12282880331729266503770798811975387193989481605146255323895287277790519607) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fae5d57846c6fed2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P05AtanH3 = N3.frac (1450563132223215309324925490957332552104530907765) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1623c632ca66f027
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-11726359209071127670401 : Int) * (1450563132223215309324925490957332552104530907765 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-17009824343884760662456738645008483360581134596615476591191226251563765 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P05AtanDown ^ 2)) * q11EdgeS002G005082P05AtanH3) = N3.frac (-17009824343884760662456738645008483360581134596615476591191226251563765) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-17009824343884760662456738645008483360581134596615476591191226251563765 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12282880331729266503770798811975387193989481605146255323895287277790519607 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082P05AtanDown ^ 2)) * q11EdgeS002G005082P05AtanH3)) = N3.frac (12282880331729266503770798811975387193989481605146255323895287277790519607) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12282880331729266503770798811975387193989481605146255323895287277790519607 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12282880331729266503770798811975387193989481605146255323895287277790519607 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082P05AtanDown ^ 2)) * q11EdgeS002G005082P05AtanH3)) = q11EdgeS002G005082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P05AtanDown ^ 2) 2 3 q11EdgeS002G005082P05AtanH3 q11EdgeS002G005082P05AtanH2 q11EdgeS002G005082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_11f565376cb8fce4 : q11EdgeS002G005082P05AtanH1 = N3.frac (74327445856556176548350405401881305390779280598137742949131166848790599953544305040396285370622939) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G005082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P05AtanH1_exact : hsum (-q11EdgeS002G005082P05AtanDown ^ 2) 1 5 = q11EdgeS002G005082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G005082P05AtanDown = N3.frac (108288315201) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108288315201 : Int) * (108288315201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11726359209071127670401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P05AtanDown ^ 2) = (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) := pow_two q11EdgeS002G005082P05AtanDown
  have hBridge8 : (q11EdgeS002G005082P05AtanDown ^ 2) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P05AtanDown ^ 2)) = N3.frac (-11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P05AtanH1 = N3.frac (74327445856556176548350405401881305390779280598137742949131166848790599953544305040396285370622939) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_11f565376cb8fce4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P05AtanH2 = N3.frac (12282880331729266503770798811975387193989481605146255323895287277790519607) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fae5d57846c6fed2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-11726359209071127670401 : Int) * (12282880331729266503770798811975387193989481605146255323895287277790519607 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-144033466891892111825118104684339540105125894781701333005096474995696816259371403469129224052407 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P05AtanDown ^ 2)) * q11EdgeS002G005082P05AtanH2) = N3.frac (-144033466891892111825118104684339540105125894781701333005096474995696816259371403469129224052407) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-144033466891892111825118104684339540105125894781701333005096474995696816259371403469129224052407 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74327445856556176548350405401881305390779280598137742949131166848790599953544305040396285370622939 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082P05AtanDown ^ 2)) * q11EdgeS002G005082P05AtanH2)) = N3.frac (74327445856556176548350405401881305390779280598137742949131166848790599953544305040396285370622939) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74327445856556176548350405401881305390779280598137742949131166848790599953544305040396285370622939 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74327445856556176548350405401881305390779280598137742949131166848790599953544305040396285370622939 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082P05AtanDown ^ 2)) * q11EdgeS002G005082P05AtanH2)) = q11EdgeS002G005082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P05AtanDown ^ 2) 1 4 q11EdgeS002G005082P05AtanH2 q11EdgeS002G005082P05AtanH1 q11EdgeS002G005082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7168b69fd89c1510 : q11EdgeS002G005082P05AtanH0 = N3.frac (90088215623306212920635767049774180259916440847634980774587429708108961762048502962304614417069537370661423799868414958647) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G005082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P05AtanH0_exact : hsum (-q11EdgeS002G005082P05AtanDown ^ 2) 0 6 = q11EdgeS002G005082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G005082P05AtanDown = N3.frac (108288315201) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108288315201 : Int) * (108288315201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11726359209071127670401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P05AtanDown ^ 2) = (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) := pow_two q11EdgeS002G005082P05AtanDown
  have hBridge8 : (q11EdgeS002G005082P05AtanDown ^ 2) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P05AtanDown ^ 2)) = N3.frac (-11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P05AtanH0 = N3.frac (90088215623306212920635767049774180259916440847634980774587429708108961762048502962304614417069537370661423799868414958647) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7168b69fd89c1510
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P05AtanH1 = N3.frac (74327445856556176548350405401881305390779280598137742949131166848790599953544305040396285370622939) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_11f565376cb8fce4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-11726359209071127670401 : Int) * (74327445856556176548350405401881305390779280598137742949131166848790599953544305040396285370622939 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-290530109735587717321403970331235341623261901387842174485647770813705008540938849732972947735286729595187219177747309513 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P05AtanDown ^ 2)) * q11EdgeS002G005082P05AtanH1) = N3.frac (-290530109735587717321403970331235341623261901387842174485647770813705008540938849732972947735286729595187219177747309513) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-290530109735587717321403970331235341623261901387842174485647770813705008540938849732972947735286729595187219177747309513 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90088215623306212920635767049774180259916440847634980774587429708108961762048502962304614417069537370661423799868414958647 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082P05AtanDown ^ 2)) * q11EdgeS002G005082P05AtanH1)) = N3.frac (90088215623306212920635767049774180259916440847634980774587429708108961762048502962304614417069537370661423799868414958647) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90088215623306212920635767049774180259916440847634980774587429708108961762048502962304614417069537370661423799868414958647 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90088215623306212920635767049774180259916440847634980774587429708108961762048502962304614417069537370661423799868414958647 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082P05AtanDown ^ 2)) * q11EdgeS002G005082P05AtanH1)) = q11EdgeS002G005082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P05AtanDown ^ 2) 0 5 q11EdgeS002G005082P05AtanH1 q11EdgeS002G005082P05AtanH0 q11EdgeS002G005082P05AtanH1_exact hBridge33
theorem q11EdgeS002G005082P05AtanP0_exact : (q11EdgeS002G005082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G005082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G005082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f9a25ad8da69a793 : q11EdgeS002G005082P05AtanP1 = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G005082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P05AtanP1_exact : (q11EdgeS002G005082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G005082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G005082P05AtanP1 = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f9a25ad8da69a793
  have hBridge2 : q11EdgeS002G005082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082P05AtanDown = N3.frac (108288315201) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108288315201 : Int) * (108288315201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11726359209071127670401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P05AtanDown ^ 2) = (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) := pow_two q11EdgeS002G005082P05AtanDown
  have hBridge10 : (q11EdgeS002G005082P05AtanDown ^ 2) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11726359209071127670401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11726359209071127670401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P05AtanP0 * (q11EdgeS002G005082P05AtanDown ^ 2)) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11726359209071127670401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11726359209071127670401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P05AtanP0 * (q11EdgeS002G005082P05AtanDown ^ 2)) = q11EdgeS002G005082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P05AtanDown ^ 2) 0 q11EdgeS002G005082P05AtanP0 q11EdgeS002G005082P05AtanP1 q11EdgeS002G005082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e39d302626219f93 : q11EdgeS002G005082P05AtanP2 = N3.frac (137507500300167242906648025291114673291500801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G005082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P05AtanP2_exact : (q11EdgeS002G005082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G005082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G005082P05AtanP2 = N3.frac (137507500300167242906648025291114673291500801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e39d302626219f93
  have hBridge2 : q11EdgeS002G005082P05AtanP1 = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f9a25ad8da69a793
  have hBridge3 : q11EdgeS002G005082P05AtanDown = N3.frac (108288315201) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108288315201 : Int) * (108288315201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11726359209071127670401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P05AtanDown ^ 2) = (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) := pow_two q11EdgeS002G005082P05AtanDown
  have hBridge10 : (q11EdgeS002G005082P05AtanDown ^ 2) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11726359209071127670401 : Int) * (11726359209071127670401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (137507500300167242906648025291114673291500801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P05AtanP1 * (q11EdgeS002G005082P05AtanDown ^ 2)) = N3.frac (137507500300167242906648025291114673291500801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137507500300167242906648025291114673291500801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (137507500300167242906648025291114673291500801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P05AtanP1 * (q11EdgeS002G005082P05AtanDown ^ 2)) = q11EdgeS002G005082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P05AtanDown ^ 2) 1 q11EdgeS002G005082P05AtanP1 q11EdgeS002G005082P05AtanP2 q11EdgeS002G005082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d0aa2c58bf12d1b6 : q11EdgeS002G005082P05AtanP3 = N3.frac (1612462342461217001257527702912768420981440675792999075768155491201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G005082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P05AtanP3_exact : (q11EdgeS002G005082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G005082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G005082P05AtanP3 = N3.frac (1612462342461217001257527702912768420981440675792999075768155491201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d0aa2c58bf12d1b6
  have hBridge2 : q11EdgeS002G005082P05AtanP2 = N3.frac (137507500300167242906648025291114673291500801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e39d302626219f93
  have hBridge3 : q11EdgeS002G005082P05AtanDown = N3.frac (108288315201) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108288315201 : Int) * (108288315201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11726359209071127670401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P05AtanDown ^ 2) = (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) := pow_two q11EdgeS002G005082P05AtanDown
  have hBridge10 : (q11EdgeS002G005082P05AtanDown ^ 2) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137507500300167242906648025291114673291500801 : Int) * (11726359209071127670401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1612462342461217001257527702912768420981440675792999075768155491201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P05AtanP2 * (q11EdgeS002G005082P05AtanDown ^ 2)) = N3.frac (1612462342461217001257527702912768420981440675792999075768155491201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1612462342461217001257527702912768420981440675792999075768155491201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1612462342461217001257527702912768420981440675792999075768155491201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P05AtanP2 * (q11EdgeS002G005082P05AtanDown ^ 2)) = q11EdgeS002G005082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P05AtanDown ^ 2) 2 q11EdgeS002G005082P05AtanP2 q11EdgeS002G005082P05AtanP3 q11EdgeS002G005082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a84f1c10bdbfef8d : q11EdgeS002G005082P05AtanP4 = N3.frac (18908312638800494398072180389614541130033011726574427215188338030753299809678862983641601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G005082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P05AtanP4_exact : (q11EdgeS002G005082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G005082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G005082P05AtanP4 = N3.frac (18908312638800494398072180389614541130033011726574427215188338030753299809678862983641601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a84f1c10bdbfef8d
  have hBridge2 : q11EdgeS002G005082P05AtanP3 = N3.frac (1612462342461217001257527702912768420981440675792999075768155491201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d0aa2c58bf12d1b6
  have hBridge3 : q11EdgeS002G005082P05AtanDown = N3.frac (108288315201) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108288315201 : Int) * (108288315201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11726359209071127670401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P05AtanDown ^ 2) = (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) := pow_two q11EdgeS002G005082P05AtanDown
  have hBridge10 : (q11EdgeS002G005082P05AtanDown ^ 2) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1612462342461217001257527702912768420981440675792999075768155491201 : Int) * (11726359209071127670401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (18908312638800494398072180389614541130033011726574427215188338030753299809678862983641601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P05AtanP3 * (q11EdgeS002G005082P05AtanDown ^ 2)) = N3.frac (18908312638800494398072180389614541130033011726574427215188338030753299809678862983641601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18908312638800494398072180389614541130033011726574427215188338030753299809678862983641601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (18908312638800494398072180389614541130033011726574427215188338030753299809678862983641601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P05AtanP3 * (q11EdgeS002G005082P05AtanDown ^ 2)) = q11EdgeS002G005082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P05AtanDown ^ 2) 3 q11EdgeS002G005082P05AtanP3 q11EdgeS002G005082P05AtanP4 q11EdgeS002G005082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_197fc6420bb38a11 : q11EdgeS002G005082P05AtanP5 = N3.frac (221725666039994172427798288488007607277031792378854870739061146128086162838956076391480878437810508250639952001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G005082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P05AtanP5_exact : (q11EdgeS002G005082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G005082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G005082P05AtanP5 = N3.frac (221725666039994172427798288488007607277031792378854870739061146128086162838956076391480878437810508250639952001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_197fc6420bb38a11
  have hBridge2 : q11EdgeS002G005082P05AtanP4 = N3.frac (18908312638800494398072180389614541130033011726574427215188338030753299809678862983641601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a84f1c10bdbfef8d
  have hBridge3 : q11EdgeS002G005082P05AtanDown = N3.frac (108288315201) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108288315201 : Int) * (108288315201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11726359209071127670401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P05AtanDown ^ 2) = (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) := pow_two q11EdgeS002G005082P05AtanDown
  have hBridge10 : (q11EdgeS002G005082P05AtanDown ^ 2) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18908312638800494398072180389614541130033011726574427215188338030753299809678862983641601 : Int) * (11726359209071127670401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (221725666039994172427798288488007607277031792378854870739061146128086162838956076391480878437810508250639952001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P05AtanP4 * (q11EdgeS002G005082P05AtanDown ^ 2)) = N3.frac (221725666039994172427798288488007607277031792378854870739061146128086162838956076391480878437810508250639952001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (221725666039994172427798288488007607277031792378854870739061146128086162838956076391480878437810508250639952001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (221725666039994172427798288488007607277031792378854870739061146128086162838956076391480878437810508250639952001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P05AtanP4 * (q11EdgeS002G005082P05AtanDown ^ 2)) = q11EdgeS002G005082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P05AtanDown ^ 2) 4 q11EdgeS002G005082P05AtanP4 q11EdgeS002G005082P05AtanP5 q11EdgeS002G005082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e9d6f173e33be6da : q11EdgeS002G005082P05AtanP6 = N3.frac (2600034805855515056248581252186191890288764090479142196791415759880919269630049980259087370261118216587680814897190136812249588422401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G005082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P05AtanP6_exact : (q11EdgeS002G005082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G005082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G005082P05AtanP6 = N3.frac (2600034805855515056248581252186191890288764090479142196791415759880919269630049980259087370261118216587680814897190136812249588422401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e9d6f173e33be6da
  have hBridge2 : q11EdgeS002G005082P05AtanP5 = N3.frac (221725666039994172427798288488007607277031792378854870739061146128086162838956076391480878437810508250639952001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_197fc6420bb38a11
  have hBridge3 : q11EdgeS002G005082P05AtanDown = N3.frac (108288315201) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108288315201 : Int) * (108288315201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11726359209071127670401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P05AtanDown ^ 2) = (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanDown) := pow_two q11EdgeS002G005082P05AtanDown
  have hBridge10 : (q11EdgeS002G005082P05AtanDown ^ 2) = N3.frac (11726359209071127670401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (221725666039994172427798288488007607277031792378854870739061146128086162838956076391480878437810508250639952001 : Int) * (11726359209071127670401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2600034805855515056248581252186191890288764090479142196791415759880919269630049980259087370261118216587680814897190136812249588422401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P05AtanP5 * (q11EdgeS002G005082P05AtanDown ^ 2)) = N3.frac (2600034805855515056248581252186191890288764090479142196791415759880919269630049980259087370261118216587680814897190136812249588422401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2600034805855515056248581252186191890288764090479142196791415759880919269630049980259087370261118216587680814897190136812249588422401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2600034805855515056248581252186191890288764090479142196791415759880919269630049980259087370261118216587680814897190136812249588422401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P05AtanP5 * (q11EdgeS002G005082P05AtanDown ^ 2)) = q11EdgeS002G005082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P05AtanDown ^ 2) 5 q11EdgeS002G005082P05AtanP5 q11EdgeS002G005082P05AtanP6 q11EdgeS002G005082P05AtanP5_exact hBridge19
def q11EdgeS002G005082P05AtanSeries : QI := ⟨((153317802951916777806249858624948688120980462870336419966660368870952462671007615852504693517450081208436801183453553220565287262067739648041340916362232841501 : Rat) / (455 * 2 ^ 520)), ((153317802953356882133844938790068582193323559372694914300344628224925936475683151667794360223729478076986370421749154357897128997821273200750644809763800103651 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G005082P05AtanShifted : QI := ⟨((153317802951916777806249858624948688120980462870336419966660368870952462671007615852504693517450081208436801183453553220565287262067739648041340916362232841501 : Rat) / (455 * 2 ^ 520)), ((153317802953356882133844938790068582193323559372694914300344628224925936475683151667794360223729478076986370421749154357897128997821273200750644809763800103651 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G005082P05AtanPositive : QI := ⟨((43866347463249362397855259014690108421902384333199788432247137631399558161643277791677450746479294991753951125332241208974508676146446453414623879306651650330618546597749993 : Rat) / (8678436279296875 * 2 ^ 520)), ((43866347463276830208207656695039810544078268745227406442163981846943047307072159208000411067474515760259791061198559066595101104162371727857802631342770061289610607396035351 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS002G005082P05AtanValue : QI := ⟨((1619168612909 : Rat) / 1099511627776), ((1619168612911 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fa1fc0f7f5a9c5eb : q11EdgeS002G005082P05AtanSeries.lo = N3.frac (153317802951916777806249858624948688120980462870336419966660368870952462671007615852504693517450081208436801183453553220565287262067739648041340916362232841501) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6d35cece65a26c7 : q11EdgeS002G005082P05AtanSeries.hi = N3.frac (153317802953356882133844938790068582193323559372694914300344628224925936475683151667794360223729478076986370421749154357897128997821273200750644809763800103651) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P05AtanSeries_exact : atser q11EdgeS002G005082P05AtanRatio = q11EdgeS002G005082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G005082P05AtanRatio q11EdgeS002G005082P05AtanDown q11EdgeS002G005082P05AtanUp q11EdgeS002G005082P05AtanH0 q11EdgeS002G005082P05AtanP6 q11EdgeS002G005082P05AtanSeries
    q11EdgeS002G005082P05AtanDown_exact q11EdgeS002G005082P05AtanUp_exact q11EdgeS002G005082P05AtanH0_exact q11EdgeS002G005082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P05AtanDown = N3.frac (108288315201) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G005082P05AtanUp = N3.frac (54144157601) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G005082P05AtanH0 = N3.frac (90088215623306212920635767049774180259916440847634980774587429708108961762048502962304614417069537370661423799868414958647) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7168b69fd89c1510
  have hBridge7 : q11EdgeS002G005082P05AtanP6 = N3.frac (2600034805855515056248581252186191890288764090479142196791415759880919269630049980259087370261118216587680814897190136812249588422401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e9d6f173e33be6da
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (108288315201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108288315201 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G005082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (108288315201 : Int) * (90088215623306212920635767049774180259916440847634980774587429708108961762048502962304614417069537370661423799868414958647 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (9755501089312235866491424739600356287857223652430768413512098718964134676941564648232224307372394937529433030291594061366229716493047 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanH0) = N3.frac (9755501089312235866491424739600356287857223652430768413512098718964134676941564648232224307372394937529433030291594061366229716493047) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (108288315201 : Int) * (2600034805855515056248581252186191890288764090479142196791415759880919269630049980259087370261118216587680814897190136812249588422401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (281553388590052854875247611245797617755459696738535433322248400657023916095333558923679880795434163112569766737167461944353196788967479817217601 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanP6) = N3.frac (281553388590052854875247611245797617755459696738535433322248400657023916095333558923679880795434163112569766737167461944353196788967479817217601) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (281553388590052854875247611245797617755459696738535433322248400657023916095333558923679880795434163112569766737167461944353196788967479817217601 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (281553388590052854875247611245797617755459696738535433322248400657023916095333558923679880795434163112569766737167461944353196788967479817217601 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanP6) / (13 : Rat)) = N3.frac (281553388590052854875247611245797617755459696738535433322248400657023916095333558923679880795434163112569766737167461944353196788967479817217601) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((9755501089312235866491424739600356287857223652430768413512098718964134676941564648232224307372394937529433030291594061366229716493047 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (281553388590052854875247611245797617755459696738535433322248400657023916095333558923679880795434163112569766737167461944353196788967479817217601 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (153317802951916777806249858624948688120980462870336419966660368870952462671007615852504693517450081208436801183453553220565287262067739648041340916362232841501 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanH0) - ((q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanP6) / (13 : Rat))) = N3.frac (153317802951916777806249858624948688120980462870336419966660368870952462671007615852504693517450081208436801183453553220565287262067739648041340916362232841501) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((9755501089312235866491424739600356287857223652430768413512098718964134676941564648232224307372394937529433030291594061366229716493047 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (281553388590052854875247611245797617755459696738535433322248400657023916095333558923679880795434163112569766737167461944353196788967479817217601 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (153317802951936486543451162324789955453767668703579302145432066351285020059053607526631366866574738800092481574871433104236888984403844371816568639949438073571 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanH0) + ((q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanP6) / (13 : Rat))) = N3.frac (153317802951936486543451162324789955453767668703579302145432066351285020059053607526631366866574738800092481574871433104236888984403844371816568639949438073571) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54144157601 : Int) * 1099511627776 - (108288315201 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G005082P05AtanUp - q11EdgeS002G005082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((153317802951936486543451162324789955453767668703579302145432066351285020059053607526631366866574738800092481574871433104236888984403844371816568639949438073571 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (153317802953356882133844938790068582193323559372694914300344628224925936475683151667794360223729478076986370421749154357897128997821273200750644809763800103651 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanH0) + ((q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G005082P05AtanUp - q11EdgeS002G005082P05AtanDown)) = N3.frac (153317802953356882133844938790068582193323559372694914300344628224925936475683151667794360223729478076986370421749154357897128997821273200750644809763800103651) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G005082P05AtanSeries.lo = N3.frac (153317802951916777806249858624948688120980462870336419966660368870952462671007615852504693517450081208436801183453553220565287262067739648041340916362232841501) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa1fc0f7f5a9c5eb
  have hBridge52 : q11EdgeS002G005082P05AtanSeries.hi = N3.frac (153317802953356882133844938790068582193323559372694914300344628224925936475683151667794360223729478076986370421749154357897128997821273200750644809763800103651) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6d35cece65a26c7
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (153317802951916777806249858624948688120980462870336419966660368870952462671007615852504693517450081208436801183453553220565287262067739648041340916362232841501 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (153317802951916777806249858624948688120980462870336419966660368870952462671007615852504693517450081208436801183453553220565287262067739648041340916362232841501 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanH0) - ((q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanP6) / (13 : Rat))) = q11EdgeS002G005082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (153317802953356882133844938790068582193323559372694914300344628224925936475683151667794360223729478076986370421749154357897128997821273200750644809763800103651 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (153317802953356882133844938790068582193323559372694914300344628224925936475683151667794360223729478076986370421749154357897128997821273200750644809763800103651 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanH0) + ((q11EdgeS002G005082P05AtanDown * q11EdgeS002G005082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G005082P05AtanUp - q11EdgeS002G005082P05AtanDown)) = q11EdgeS002G005082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_20250a33cb3f9119 : q11EdgeS002G005082P05AtanShifted.lo = N3.frac (153317802951916777806249858624948688120980462870336419966660368870952462671007615852504693517450081208436801183453553220565287262067739648041340916362232841501) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_058028ef8b799eb0 : q11EdgeS002G005082P05AtanShifted.hi = N3.frac (153317802953356882133844938790068582193323559372694914300344628224925936475683151667794360223729478076986370421749154357897128997821273200750644809763800103651) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P05AtanShifted_exact : atanS q11EdgeS002G005082P05AtanReduced = q11EdgeS002G005082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G005082P05AtanReduced q11EdgeS002G005082P05AtanRatio q11EdgeS002G005082P05AtanIndex q11EdgeS002G005082P05AtanSeries q11EdgeS002G005082P05AtanShifted
    q11EdgeS002G005082P05AtanIndex_exact q11EdgeS002G005082P05AtanRatio_exact q11EdgeS002G005082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P05AtanSeries.lo = N3.frac (153317802951916777806249858624948688120980462870336419966660368870952462671007615852504693517450081208436801183453553220565287262067739648041340916362232841501) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa1fc0f7f5a9c5eb
  have hBridge5 : q11EdgeS002G005082P05AtanSeries.hi = N3.frac (153317802953356882133844938790068582193323559372694914300344628224925936475683151667794360223729478076986370421749154357897128997821273200750644809763800103651) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6d35cece65a26c7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (153317802951916777806249858624948688120980462870336419966660368870952462671007615852504693517450081208436801183453553220565287262067739648041340916362232841501 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (153317802951916777806249858624948688120980462870336419966660368870952462671007615852504693517450081208436801183453553220565287262067739648041340916362232841501 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G005082P05AtanSeries.lo) = N3.frac (153317802951916777806249858624948688120980462870336419966660368870952462671007615852504693517450081208436801183453553220565287262067739648041340916362232841501) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (153317802953356882133844938790068582193323559372694914300344628224925936475683151667794360223729478076986370421749154357897128997821273200750644809763800103651 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (153317802953356882133844938790068582193323559372694914300344628224925936475683151667794360223729478076986370421749154357897128997821273200750644809763800103651 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G005082P05AtanSeries.hi) = N3.frac (153317802953356882133844938790068582193323559372694914300344628224925936475683151667794360223729478076986370421749154357897128997821273200750644809763800103651) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G005082P05AtanShifted.lo = N3.frac (153317802951916777806249858624948688120980462870336419966660368870952462671007615852504693517450081208436801183453553220565287262067739648041340916362232841501) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20250a33cb3f9119
  have hBridge17 : q11EdgeS002G005082P05AtanShifted.hi = N3.frac (153317802953356882133844938790068582193323559372694914300344628224925936475683151667794360223729478076986370421749154357897128997821273200750644809763800103651) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_058028ef8b799eb0
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (153317802951916777806249858624948688120980462870336419966660368870952462671007615852504693517450081208436801183453553220565287262067739648041340916362232841501 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (153317802951916777806249858624948688120980462870336419966660368870952462671007615852504693517450081208436801183453553220565287262067739648041340916362232841501 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G005082P05AtanSeries.lo) = q11EdgeS002G005082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (153317802953356882133844938790068582193323559372694914300344628224925936475683151667794360223729478076986370421749154357897128997821273200750644809763800103651 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (153317802953356882133844938790068582193323559372694914300344628224925936475683151667794360223729478076986370421749154357897128997821273200750644809763800103651 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G005082P05AtanSeries.hi) = q11EdgeS002G005082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G005082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9cf11c004efa357b : q11EdgeS002G005082P05AtanPositive.lo = N3.frac (43866347463249362397855259014690108421902384333199788432247137631399558161643277791677450746479294991753951125332241208974508676146446453414623879306651650330618546597749993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e1f7a7c3432fa6c3 : q11EdgeS002G005082P05AtanPositive.hi = N3.frac (43866347463276830208207656695039810544078268745227406442163981846943047307072159208000411067474515760259791061198559066595101104162371727857802631342770061289610607396035351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P05AtanPositive_exact : atanP q11EdgeS002G005082P05AtanMagnitude = q11EdgeS002G005082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G005082P05AtanMagnitude q11EdgeS002G005082P05AtanReduced q11EdgeS002G005082P05AtanShifted q11EdgeS002G005082P05AtanPositive
    q11EdgeS002G005082P05AtanReduced_exact q11EdgeS002G005082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P05AtanMagnitude = N3.frac (152697852643540823357) (15038852505000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15038852505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15038852504999999999 rfl
  have hInt7 : (1 : Int) * 15038852505000000000 < (152697852643540823357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137659000138540823356 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G005082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G005082P05AtanShifted.lo = N3.frac (153317802951916777806249858624948688120980462870336419966660368870952462671007615852504693517450081208436801183453553220565287262067739648041340916362232841501) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20250a33cb3f9119
  have hBridge24 : q11EdgeS002G005082P05AtanShifted.hi = N3.frac (153317802953356882133844938790068582193323559372694914300344628224925936475683151667794360223729478076986370421749154357897128997821273200750644809763800103651) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_058028ef8b799eb0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (153317802953356882133844938790068582193323559372694914300344628224925936475683151667794360223729478076986370421749154357897128997821273200750644809763800103651 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (43866347463249362397855259014690108421902384333199788432247137631399558161643277791677450746479294991753951125332241208974508676146446453414623879306651650330618546597749993 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082P05AtanShifted.hi) = N3.frac (43866347463249362397855259014690108421902384333199788432247137631399558161643277791677450746479294991753951125332241208974508676146446453414623879306651650330618546597749993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (153317802951916777806249858624948688120980462870336419966660368870952462671007615852504693517450081208436801183453553220565287262067739648041340916362232841501 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (43866347463276830208207656695039810544078268745227406442163981846943047307072159208000411067474515760259791061198559066595101104162371727857802631342770061289610607396035351 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082P05AtanShifted.lo) = N3.frac (43866347463276830208207656695039810544078268745227406442163981846943047307072159208000411067474515760259791061198559066595101104162371727857802631342770061289610607396035351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G005082P05AtanPositive.lo = N3.frac (43866347463249362397855259014690108421902384333199788432247137631399558161643277791677450746479294991753951125332241208974508676146446453414623879306651650330618546597749993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cf11c004efa357b
  have hBridge46 : q11EdgeS002G005082P05AtanPositive.hi = N3.frac (43866347463276830208207656695039810544078268745227406442163981846943047307072159208000411067474515760259791061198559066595101104162371727857802631342770061289610607396035351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1f7a7c3432fa6c3
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (43866347463249362397855259014690108421902384333199788432247137631399558161643277791677450746479294991753951125332241208974508676146446453414623879306651650330618546597749993 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (43866347463249362397855259014690108421902384333199788432247137631399558161643277791677450746479294991753951125332241208974508676146446453414623879306651650330618546597749993 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082P05AtanShifted.hi) = q11EdgeS002G005082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (43866347463276830208207656695039810544078268745227406442163981846943047307072159208000411067474515760259791061198559066595101104162371727857802631342770061289610607396035351 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (43866347463276830208207656695039810544078268745227406442163981846943047307072159208000411067474515760259791061198559066595101104162371727857802631342770061289610607396035351 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082P05AtanShifted.lo) = q11EdgeS002G005082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G005082P05AtanValue_exact : atanI q11EdgeS002G005082P05AtanArgument = q11EdgeS002G005082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G005082P05AtanArgument q11EdgeS002G005082P05AtanMagnitude q11EdgeS002G005082P05AtanPositive q11EdgeS002G005082P05AtanValue
    q11EdgeS002G005082P05AtanMagnitude_exact q11EdgeS002G005082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P05AtanArgument = N3.frac (152697852643540823357) (15038852505000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15038852505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15038852504999999999 rfl
  have hInt7 : (0 : Int) * 15038852505000000000 ≤ (152697852643540823357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152697852643540823357 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G005082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082P05AtanPositive.lo = N3.frac (43866347463249362397855259014690108421902384333199788432247137631399558161643277791677450746479294991753951125332241208974508676146446453414623879306651650330618546597749993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cf11c004efa357b
  have hBridge10 : q11EdgeS002G005082P05AtanPositive.hi = N3.frac (43866347463276830208207656695039810544078268745227406442163981846943047307072159208000411067474515760259791061198559066595101104162371727857802631342770061289610607396035351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1f7a7c3432fa6c3
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1619168612909 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (43866347463249362397855259014690108421902384333199788432247137631399558161643277791677450746479294991753951125332241208974508676146446453414623879306651650330618546597749993 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26361345202365309666009998441926814120475699630266711276633236214465188282830502823334680164441992693434730843260787979042526280811086809695911771036632342627401502522605568 rfl
  have hInt13 : (43866347463249362397855259014690108421902384333199788432247137631399558161643277791677450746479294991753951125332241208974508676146446453414623879306651650330618546597749993 : Int) * 1099511627776 < ((1619168612909 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3426509329489581351110027799204338164695742988725178307664715235209629264452035626103077675723735136638337982300008667141350753756470267089377830026689257372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS002G005082P05AtanPositive.lo) = N3.frac (1619168612909) 1099511627776 := root129_rdn_cert (1619168612909 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1619168612911 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (43866347463276830208207656695039810544078268745227406442163981846943047307072159208000411067474515760259791061198559066595101104162371727857802631342770061289610607396035351 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26774667542517656354677481471123958676215207762877915525566835573886966439682403434411577820614008109844254381534578078108753800042531403879450548177188695210893466849509375 rfl
  have hInt17 : (43866347463276830208207656695039810544078268745227406442163981846943047307072159208000411067474515760259791061198559066595101104162371727857802631342770061289610607396035351 : Int) * 1099511627776 ≤ (1619168612911 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3013186989337234662442544770007193608956234856113974058731115875787851107600135015026180019551719720228814444026218568075123234525025672905839052886132904789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS002G005082P05AtanPositive.hi) = N3.frac (1619168612911) 1099511627776 := root129_rup_cert (1619168612911 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G005082P05AtanValue.lo = N3.frac (1619168612909) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G005082P05AtanValue.hi = N3.frac (1619168612911) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1619168612909 : Int) * 1099511627776 = (1619168612909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G005082P05AtanPositive.lo) = q11EdgeS002G005082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1619168612911 : Int) * 1099511627776 = (1619168612911 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G005082P05AtanPositive.hi) = q11EdgeS002G005082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G005082P05 : EV := ⟨⟨((-720763478269 : Rat) / 1099511627776), ((-360381739133 : Rat) / 549755813888)⟩, ⟨((116497100759 : Rat) / 274877906944), ((465988403037 : Rat) / 1099511627776)⟩, ⟨((1619168612909 : Rat) / 1099511627776), ((1619168612911 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G005082P05AtU_exact : edge q11EdgeS002G005082P05U q11EdgeS002G005082Y = q11EdgeS002G005082P05 := by
  refine q11Edge082_exact q11EdgeS002G005082P05U q11EdgeS002G005082Y q11EdgeS002G005082P05LogArgument q11EdgeS002G005082P05AtanArgument q11EdgeS002G005082P05LogValue q11EdgeS002G005082P05AtanValue q11EdgeS002G005082P05
    q11EdgeS002G005082P05LogArgument_exact q11EdgeS002G005082P05AtanArgument_exact q11EdgeS002G005082P05LogValue_exact q11EdgeS002G005082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P05U = N3.frac (152697852643540823357) (100431279122570402500) := rfl
  have hBridge5 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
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
  have hInt17 : 0 < (100431279122570402500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100431279122570402499 rfl
  have hInt18 : (0 : Int) * 100431279122570402500 ≤ (152697852643540823357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152697852643540823357 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G005082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40172511649028161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40172511649028160 rfl
  have hInt22 : (0 : Int) * 40172511649028161 ≤ (6015541002000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6015541002000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G005082P05LogValue.lo = N3.frac (116497100759) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G005082P05LogValue.hi = N3.frac (465988403037) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (116497100759 : Int) * (274877906944 : Int) = (116497100759 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P05LogValue.lo) = N3.frac (116497100759) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (465988403037 : Int) * (1099511627776 : Int) = (465988403037 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P05LogValue.hi) = N3.frac (465988403037) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G005082P05AtanValue.lo = N3.frac (1619168612909) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G005082P05AtanValue.hi = N3.frac (1619168612911) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((116497100759 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-158380806185 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P05LogValue.lo) - (1 : Rat)) = N3.frac (-158380806185) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (100431279122570402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5521267959384159413696724992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (152697852643540823357 : Int) * (-158380806185 : Int) * (5521267959384159413696724992000 : Int) = (-4836881800880465807248067612609 : Int) * 100431279122570402500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4836881800880465807248067612609) (5521267959384159413696724992000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6015541002000000 : Int) * (1619168612909 : Int) * (345079247461509963356045312 : Int) = (76095118594574656209515625 : Int) * 40172511649028161 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G005082Y * q11EdgeS002G005082P05AtanValue.lo) = N3.frac (76095118594574656209515625) (345079247461509963356045312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5521267959384159413696724992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5521267959384159413696724992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4836881800880465807248067612609 : Int) * 345079247461509963356045312 + (76095118594574656209515625 : Int) * 5521267959384159413696724992000) * (5521267959384159413696724992000 : Int) = (-3619359903367271307895817612609 : Int) * 5521267959384159413696724992000 * 345079247461509963356045312 := rfl
  have hBridge57 : ((q11EdgeS002G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P05AtanValue.lo)) = N3.frac (-3619359903367271307895817612609) (5521267959384159413696724992000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((465988403037 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-633523224739 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P05LogValue.hi) - (1 : Rat)) = N3.frac (-633523224739) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (100431279122570402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110425359187683188273934499840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (152697852643540823357 : Int) * (-633523224739 : Int) * (110425359187683188273934499840000 : Int) = (-96737636017456618292317811428823 : Int) * 100431279122570402500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P05LogValue.hi) - (1 : Rat))) = N3.frac (-96737636017456618292317811428823) (110425359187683188273934499840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6015541002000000 : Int) * (1619168612911 : Int) * (345079247461509963356045312 : Int) = (76095118594668649037671875 : Int) * 40172511649028161 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G005082Y * q11EdgeS002G005082P05AtanValue.hi) = N3.frac (76095118594668649037671875) (345079247461509963356045312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110425359187683188273934499840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110425359187683188273934499840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-96737636017456618292317811428823 : Int) * 345079247461509963356045312 + (76095118594668649037671875 : Int) * 110425359187683188273934499840000) * (110425359187683188273934499840000 : Int) = (-72387198067162650600262811428823 : Int) * 110425359187683188273934499840000 * 345079247461509963356045312 := rfl
  have hBridge77 : ((q11EdgeS002G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P05AtanValue.hi)) = N3.frac (-72387198067162650600262811428823) (110425359187683188273934499840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5521267959384159413696724992000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-720763478269 : Int) * 5521267959384159413696724992000 ≤ (-3619359903367271307895817612609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2376018888880320065729426620416 rfl
  have hInt80 : (-3619359903367271307895817612609 : Int) * 1099511627776 < ((-720763478269 : Int)+1) * 5521267959384159413696724992000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3145249070503839347967298371583 rfl
  have hBridge81 : (rdn ((q11EdgeS002G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P05AtanValue.lo))) = N3.frac (-720763478269) 1099511627776 := root129_rdn_cert (-720763478269 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110425359187683188273934499840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-720763478266 : Int)-1) * 110425359187683188273934499840000 < (-72387198067162650600262811428823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27633510315550830506041883492351 rfl
  have hInt84 : (-72387198067162650600262811428823 : Int) * 1099511627776 ≤ (-720763478266 : Int) * 110425359187683188273934499840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82791848872132357767892616347648 rfl
  have hBridge85 : (rup ((q11EdgeS002G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P05AtanValue.hi))) = N3.frac (-720763478266) 1099511627776 := root129_rup_cert (-720763478266 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G005082P05.g.lo = N3.frac (-720763478269) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-720763478269 : Int) * 1099511627776 = (-720763478269 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P05AtanValue.lo))) = q11EdgeS002G005082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G005082P05.g.hi = N3.frac (-360381739133) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-720763478266 : Int) * 549755813888 = (-360381739133 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P05AtanValue.hi))) = q11EdgeS002G005082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G005082P05.l.lo = N3.frac (116497100759) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (116497100759 : Int) * 274877906944 = (116497100759 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P05LogValue.lo) = q11EdgeS002G005082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G005082P05.l.hi = N3.frac (465988403037) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (465988403037 : Int) * 1099511627776 = (465988403037 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P05LogValue.hi) = q11EdgeS002G005082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G005082P05.a.lo = N3.frac (1619168612909) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1619168612909 : Int) * 1099511627776 = (1619168612909 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G005082P05AtanValue.lo = q11EdgeS002G005082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G005082P05.a.hi = N3.frac (1619168612911) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1619168612911 : Int) * 1099511627776 = (1619168612911 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G005082P05AtanValue.hi = q11EdgeS002G005082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G005082P05_exact : edge (q11EdgeS002G005082X - pinnedEdge 5) q11EdgeS002G005082Y = q11EdgeS002G005082P05 := by
  rw [q11EdgeS002G005082P05U_exact]
  exact q11EdgeS002G005082P05AtU_exact

end Li2Lean.P0.Q11Data
end
