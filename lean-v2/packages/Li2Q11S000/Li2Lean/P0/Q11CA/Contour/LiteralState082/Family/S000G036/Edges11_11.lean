/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G036.Coordinates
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
def q11EdgeS000G036082F02U : Rat := ((981648513516133982701 : Rat) / 200156827609215245000)
def q11EdgeS000G036082F02LogArgument : Rat := ((963798288021532615781703035324796167255401 : Rat) / 40062755638585110169598444740410025000000)
def q11EdgeS000G036082F02AtanArgument : Rat := ((981648513516133982701 : Rat) / 12825128970000000000)
theorem q11EdgeS000G036082F02U_exact : q11EdgeS000G036082X + frequencyEdge 2 = q11EdgeS000G036082F02U := by
  have hBridge1 : q11EdgeS000G036082X = N3.frac (481256444493095870201) (200156827609215245000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481256444493095870201 : Int) * 2 + (5 : Int) * 200156827609215245000) * (200156827609215245000 : Int) = (981648513516133982701 : Int) * 200156827609215245000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G036082X + frequencyEdge 2) = N3.frac (981648513516133982701) (200156827609215245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G036082F02U = N3.frac (981648513516133982701) (200156827609215245000) := rfl
  have hInt9 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (981648513516133982701 : Int) * 200156827609215245000 = (981648513516133982701 : Int) * 200156827609215245000 := rfl
  have hBridge12 : (q11EdgeS000G036082X + frequencyEdge 2) = q11EdgeS000G036082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G036082F02LogArgument_exact : q11EdgeS000G036082F02U ^ 2 + q11EdgeS000G036082Y ^ 2 = q11EdgeS000G036082F02LogArgument := by
  have hBridge1 : q11EdgeS000G036082F02U = N3.frac (981648513516133982701) (200156827609215245000) := rfl
  have hInt2 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (981648513516133982701 : Int) * (981648513516133982701 : Int) * (40062755638585110169598444740410025000000 : Int) = (963633804088435482520803035324796167255401 : Int) * 200156827609215245000 * 200156827609215245000 := rfl
  have hBridge6 : (q11EdgeS000G036082F02U * q11EdgeS000G036082F02U) = N3.frac (963633804088435482520803035324796167255401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F02U ^ 2) = (q11EdgeS000G036082F02U * q11EdgeS000G036082F02U) := pow_two q11EdgeS000G036082F02U
  have hBridge8 : (q11EdgeS000G036082F02U ^ 2) = N3.frac (963633804088435482520803035324796167255401) (40062755638585110169598444740410025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt10 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1602510225543404406783937789616401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2565025794000000 : Int) * (2565025794000000 : Int) * (1602510225543404406783937789616401 : Int) = (6579357323885330436000000000000 : Int) * 40031365521843049 * 40031365521843049 := rfl
  have hBridge14 : (q11EdgeS000G036082Y * q11EdgeS000G036082Y) = N3.frac (6579357323885330436000000000000) (1602510225543404406783937789616401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G036082Y ^ 2) = (q11EdgeS000G036082Y * q11EdgeS000G036082Y) := pow_two q11EdgeS000G036082Y
  have hBridge16 : (q11EdgeS000G036082Y ^ 2) = N3.frac (6579357323885330436000000000000) (1602510225543404406783937789616401) := hBridge15.trans hBridge14
  have hInt17 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1602510225543404406783937789616401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((963633804088435482520803035324796167255401 : Int) * 1602510225543404406783937789616401 + (6579357323885330436000000000000 : Int) * 40062755638585110169598444740410025000000) * (40062755638585110169598444740410025000000 : Int) = (963798288021532615781703035324796167255401 : Int) * 40062755638585110169598444740410025000000 * 1602510225543404406783937789616401 := rfl
  have hBridge21 : ((q11EdgeS000G036082F02U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = N3.frac (963798288021532615781703035324796167255401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G036082F02LogArgument = N3.frac (963798288021532615781703035324796167255401) (40062755638585110169598444740410025000000) := rfl
  have hInt23 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (963798288021532615781703035324796167255401 : Int) * 40062755638585110169598444740410025000000 = (963798288021532615781703035324796167255401 : Int) * 40062755638585110169598444740410025000000 := rfl
  have hBridge26 : ((q11EdgeS000G036082F02U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = q11EdgeS000G036082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G036082F02AtanArgument_exact : q11EdgeS000G036082F02U / q11EdgeS000G036082Y = q11EdgeS000G036082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G036082F02U = N3.frac (981648513516133982701) (200156827609215245000) := rfl
  have hBridge2 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2565025794000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (981648513516133982701 : Int) * 40031365521843049 * (12825128970000000000 : Int) = (981648513516133982701 : Int) * 200156827609215245000 * (2565025794000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G036082F02U / q11EdgeS000G036082Y) = N3.frac (981648513516133982701) (12825128970000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G036082F02AtanArgument = N3.frac (981648513516133982701) (12825128970000000000) := rfl
  have hInt10 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (981648513516133982701 : Int) * 12825128970000000000 = (981648513516133982701 : Int) * 12825128970000000000 := rfl
  have hBridge13 : (q11EdgeS000G036082F02U / q11EdgeS000G036082Y) = q11EdgeS000G036082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G036082F02LogK : Int := 5
def q11EdgeS000G036082F02LogDown : Rat := ((51662473799 : Rat) / 68719476736)
def q11EdgeS000G036082F02LogUp : Rat := ((826599580785 : Rat) / 1099511627776)
def q11EdgeS000G036082F02LogY : Rat := ((-17057002937 : Rat) / 120381950535)
theorem q11EdgeS000G036082F02LogK_exact : logRed q11EdgeS000G036082F02LogArgument = q11EdgeS000G036082F02LogK := by
  have hBridge1 : q11EdgeS000G036082F02LogArgument = N3.frac (963798288021532615781703035324796167255401) (40062755638585110169598444740410025000000) := rfl
  have hInt2 : (40062755638585110169598444740410025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-16528197861849055698484453419397527095399 : Int) * 963798288021532615781703035324796167255401 + (397622393902155144218911308867619506552933 : Int) * 40062755638585110169598444740410025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G036082F02LogArgument.num = (963798288021532615781703035324796167255401 : Int) ∧ q11EdgeS000G036082F02LogArgument.den = (40062755638585110169598444740410025000000 : Nat) := N3.canonical hInt2 (-16528197861849055698484453419397527095399) (397622393902155144218911308867619506552933) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 963798288021532615781703035324796167255401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (963798288021532615781703035324796167255401 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 963798288021532615781703035324796167255401 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40062755638585110169598444740410025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40062755638585110169598444740410025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40062755638585110169598444740410025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1282008180434723525427150231693120800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (963798288021532615781703035324796167255401 : Int) * 1 * (1282008180434723525427150231693120800000000 : Int) = (963798288021532615781703035324796167255401 : Int) * 40062755638585110169598444740410025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G036082F02LogArgument / pow2z (5 : Int)) = N3.frac (963798288021532615781703035324796167255401) (1282008180434723525427150231693120800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1282008180434723525427150231693120800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1282008180434723525427150231693120799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (963798288021532615781703035324796167255401 : Int) * 3 ≤ (4 : Int) * 1282008180434723525427150231693120800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2236637857674296254363491820798094698233797 rfl
  have hBridge42 : (q11EdgeS000G036082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1282008180434723525427150231693120800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1282008180434723525427150231693120799999999 rfl
  have hInt45 : (2 : Int) * 1282008180434723525427150231693120800000000 ≤ (963798288021532615781703035324796167255401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327378503195150796490808642588146901766203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G036082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 134 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G036082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G036082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 963798288021532615781703035324796167255401 : Int) - (Nat.log2 40062755638585110169598444740410025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G036082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G036082F02LogDown_exact : rdn (q11EdgeS000G036082F02LogArgument / pow2z q11EdgeS000G036082F02LogK) = q11EdgeS000G036082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G036082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G036082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F02LogArgument = N3.frac (963798288021532615781703035324796167255401) (40062755638585110169598444740410025000000) := rfl
  have hInt10 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1282008180434723525427150231693120800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (963798288021532615781703035324796167255401 : Int) * 1 * (1282008180434723525427150231693120800000000 : Int) = (963798288021532615781703035324796167255401 : Int) * 40062755638585110169598444740410025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F02LogArgument / pow2z q11EdgeS000G036082F02LogK) = N3.frac (963798288021532615781703035324796167255401) (1282008180434723525427150231693120800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1282008180434723525427150231693120800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826599580784 : Int) * 1282008180434723525427150231693120800000000 ≤ (963798288021532615781703035324796167255401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1276311921390544998084538897721196637618176 rfl
  have hInt18 : (963798288021532615781703035324796167255401 : Int) * 1099511627776 < ((826599580784 : Int)+1) * 1282008180434723525427150231693120800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5696259044178527342611333971924162381823 rfl
  have hBridge19 : (rdn (q11EdgeS000G036082F02LogArgument / pow2z q11EdgeS000G036082F02LogK)) = N3.frac (826599580784) 1099511627776 := root129_rdn_cert (826599580784 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082F02LogDown = N3.frac (51662473799) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826599580784 : Int) * 68719476736 = (51662473799 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G036082F02LogArgument / pow2z q11EdgeS000G036082F02LogK)) = q11EdgeS000G036082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082F02LogUp_exact : rup (q11EdgeS000G036082F02LogArgument / pow2z q11EdgeS000G036082F02LogK) = q11EdgeS000G036082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G036082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G036082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F02LogArgument = N3.frac (963798288021532615781703035324796167255401) (40062755638585110169598444740410025000000) := rfl
  have hInt10 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1282008180434723525427150231693120800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (963798288021532615781703035324796167255401 : Int) * 1 * (1282008180434723525427150231693120800000000 : Int) = (963798288021532615781703035324796167255401 : Int) * 40062755638585110169598444740410025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F02LogArgument / pow2z q11EdgeS000G036082F02LogK) = N3.frac (963798288021532615781703035324796167255401) (1282008180434723525427150231693120800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1282008180434723525427150231693120800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826599580785 : Int)-1) * 1282008180434723525427150231693120800000000 < (963798288021532615781703035324796167255401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1276311921390544998084538897721196637618175 rfl
  have hInt18 : (963798288021532615781703035324796167255401 : Int) * 1099511627776 ≤ (826599580785 : Int) * 1282008180434723525427150231693120800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5696259044178527342611333971924162381824 rfl
  have hBridge19 : (rup (q11EdgeS000G036082F02LogArgument / pow2z q11EdgeS000G036082F02LogK)) = N3.frac (826599580785) 1099511627776 := root129_rup_cert (826599580785 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082F02LogUp = N3.frac (826599580785) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826599580785 : Int) * 1099511627776 = (826599580785 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G036082F02LogArgument / pow2z q11EdgeS000G036082F02LogK)) = q11EdgeS000G036082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082F02LogY_exact : logCoordinate q11EdgeS000G036082F02LogDown = q11EdgeS000G036082F02LogY := by
  have hBridge1 : q11EdgeS000G036082F02LogDown = N3.frac (51662473799) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((51662473799 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-17057002937 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G036082F02LogDown - (1 : Rat)) = N3.frac (-17057002937) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((51662473799 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (120381950535 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G036082F02LogDown + (1 : Rat)) = N3.frac (120381950535) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-17057002937 : Int) * 68719476736 * (120381950535 : Int) = (-17057002937 : Int) * 68719476736 * (120381950535 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G036082F02LogDown - (1 : Rat)) / (q11EdgeS000G036082F02LogDown + (1 : Rat))) = N3.frac (-17057002937) (120381950535) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G036082F02LogDown = ((q11EdgeS000G036082F02LogDown - (1 : Rat)) / (q11EdgeS000G036082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G036082F02LogDown = N3.frac (-17057002937) (120381950535) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G036082F02LogY = N3.frac (-17057002937) (120381950535) := rfl
  have hInt23 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-17057002937 : Int) * 120381950535 = (-17057002937 : Int) * 120381950535 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G036082F02LogDown = q11EdgeS000G036082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G036082F02LogH0 : Rat := ((2359484477579032338324151199941971999260326674712274283327261114711534028637435772313427036103387622423576537708 : Rat) / 2343609172713653742555356984565774165378038620814580443223333524750933466815152268509661483122053685399541015625)
def q11EdgeS000G036082F02LogH1 : Rat := ((54565309844827010740447085596765064728164540149258679833362576014404996553417028314098707 : Rat) / 161719517677410133941306570270819665924863781604797154017863955671362706567309540522265625)
def q11EdgeS000G036082F02LogH2 : Rat := ((2264387493165613572347078772926438425268594101460584326372613311328 : Rat) / 11159370215099261646047582623633955258935797625763177707958595515625)
def q11EdgeS000G036082F02LogH3 : Rat := ((111752592871260687359051627511253750654608187 : Rat) / 770046469258297743101141579873838827449085625)
def q11EdgeS000G036082F02LogH4 : Rat := ((6001052826054018306748 : Rat) / 53136651386907684882825)
def q11EdgeS000G036082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082F02LogP1 : Rat := ((290941349192826625969 : Rat) / 14491814014611186786225)
def q11EdgeS000G036082F02LogP2 : Rat := ((84646868670142278402260692044588625188961 : Rat) / 210012673434081202663947703601956043849750625)
def q11EdgeS000G036082F02LogP3 : Rat := ((24627274175839200584791879948612372151444677948172714694728209 : Rat) / 3043464604117980448922067988263805979709762988844503011261435140625)
def q11EdgeS000G036082F02LogP4 : Rat := ((7165092375660314411361496704346964136390775726524376435984310738265647372956259521 : Rat) / 44105323002930036529447246437496272524962849528581042004871987910371647245629874687890625)
def q11EdgeS000G036082F02LogP5 : Rat := ((2084621642865847228160439864218303638953290510959938374309367676408697326126020504780517929453162100849 : Rat) / 639166138012814657060551904881574772375828714767612848151818234022981854585950618684453131760560096018056640625)
def q11EdgeS000G036082F02LogP6 : Rat := ((606502633331956376404684183237838632828819271599701523597103307157584235027555854145937402947527321157445322425736380347681 : Rat) / 9262676796519015456530607139852614520674266217878319286222862977771908755699250575859205575444174638936032022946390176503613525390625)
theorem q11EdgeS000G036082F02LogH6_exact : hsum (q11EdgeS000G036082F02LogY ^ 2) 6 0 = q11EdgeS000G036082F02LogH6 := by
  have hBridge1 : q11EdgeS000G036082F02LogY = N3.frac (-17057002937) (120381950535) := rfl
  have hInt2 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17057002937 : Int) * (-17057002937 : Int) * (14491814014611186786225 : Int) = (290941349192826625969 : Int) * 120381950535 * 120381950535 := rfl
  have hBridge6 : (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) = N3.frac (290941349192826625969) (14491814014611186786225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F02LogY ^ 2) = (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) := pow_two q11EdgeS000G036082F02LogY
  have hBridge8 : (q11EdgeS000G036082F02LogY ^ 2) = N3.frac (290941349192826625969) (14491814014611186786225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G036082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G036082F02LogH5_exact : hsum (q11EdgeS000G036082F02LogY ^ 2) 5 1 = q11EdgeS000G036082F02LogH5 := by
  have hBridge1 : q11EdgeS000G036082F02LogY = N3.frac (-17057002937) (120381950535) := rfl
  have hInt2 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17057002937 : Int) * (-17057002937 : Int) * (14491814014611186786225 : Int) = (290941349192826625969 : Int) * 120381950535 * 120381950535 := rfl
  have hBridge6 : (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) = N3.frac (290941349192826625969) (14491814014611186786225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F02LogY ^ 2) = (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) := pow_two q11EdgeS000G036082F02LogY
  have hBridge8 : (q11EdgeS000G036082F02LogY ^ 2) = N3.frac (290941349192826625969) (14491814014611186786225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (290941349192826625969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14491814014611186786225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G036082F02LogY ^ 2) * q11EdgeS000G036082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082F02LogY ^ 2) * q11EdgeS000G036082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082F02LogY ^ 2) * q11EdgeS000G036082F02LogH6)) = q11EdgeS000G036082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F02LogY ^ 2) 5 0 q11EdgeS000G036082F02LogH6 q11EdgeS000G036082F02LogH5 q11EdgeS000G036082F02LogH6_exact hBridge32
theorem q11EdgeS000G036082F02LogH4_exact : hsum (q11EdgeS000G036082F02LogY ^ 2) 4 2 = q11EdgeS000G036082F02LogH4 := by
  have hBridge1 : q11EdgeS000G036082F02LogY = N3.frac (-17057002937) (120381950535) := rfl
  have hInt2 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17057002937 : Int) * (-17057002937 : Int) * (14491814014611186786225 : Int) = (290941349192826625969 : Int) * 120381950535 * 120381950535 := rfl
  have hBridge6 : (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) = N3.frac (290941349192826625969) (14491814014611186786225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F02LogY ^ 2) = (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) := pow_two q11EdgeS000G036082F02LogY
  have hBridge8 : (q11EdgeS000G036082F02LogY ^ 2) = N3.frac (290941349192826625969) (14491814014611186786225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F02LogH4 = N3.frac (6001052826054018306748) (53136651386907684882825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (159409954160723054648475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (290941349192826625969 : Int) * (1 : Int) * (159409954160723054648475 : Int) = (290941349192826625969 : Int) * 14491814014611186786225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G036082F02LogY ^ 2) * q11EdgeS000G036082F02LogH5) = N3.frac (290941349192826625969) (159409954160723054648475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (159409954160723054648475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53136651386907684882825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 159409954160723054648475 + (290941349192826625969 : Int) * 9) * (53136651386907684882825 : Int) = (6001052826054018306748 : Int) * 9 * 159409954160723054648475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082F02LogY ^ 2) * q11EdgeS000G036082F02LogH5)) = N3.frac (6001052826054018306748) (53136651386907684882825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53136651386907684882825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53136651386907684882825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6001052826054018306748 : Int) * 53136651386907684882825 = (6001052826054018306748 : Int) * 53136651386907684882825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082F02LogY ^ 2) * q11EdgeS000G036082F02LogH5)) = q11EdgeS000G036082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F02LogY ^ 2) 4 1 q11EdgeS000G036082F02LogH5 q11EdgeS000G036082F02LogH4 q11EdgeS000G036082F02LogH5_exact hBridge32
theorem q11EdgeS000G036082F02LogH3_exact : hsum (q11EdgeS000G036082F02LogY ^ 2) 3 3 = q11EdgeS000G036082F02LogH3 := by
  have hBridge1 : q11EdgeS000G036082F02LogY = N3.frac (-17057002937) (120381950535) := rfl
  have hInt2 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17057002937 : Int) * (-17057002937 : Int) * (14491814014611186786225 : Int) = (290941349192826625969 : Int) * 120381950535 * 120381950535 := rfl
  have hBridge6 : (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) = N3.frac (290941349192826625969) (14491814014611186786225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F02LogY ^ 2) = (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) := pow_two q11EdgeS000G036082F02LogY
  have hBridge8 : (q11EdgeS000G036082F02LogY ^ 2) = N3.frac (290941349192826625969) (14491814014611186786225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F02LogH3 = N3.frac (111752592871260687359051627511253750654608187) (770046469258297743101141579873838827449085625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F02LogH4 = N3.frac (6001052826054018306748) (53136651386907684882825) := rfl
  have hInt19 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53136651386907684882825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (770046469258297743101141579873838827449085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (290941349192826625969 : Int) * (6001052826054018306748 : Int) * (770046469258297743101141579873838827449085625 : Int) = (1745954405789581201745687529276775304738812 : Int) * 14491814014611186786225 * 53136651386907684882825 := rfl
  have hBridge23 : ((q11EdgeS000G036082F02LogY ^ 2) * q11EdgeS000G036082F02LogH4) = N3.frac (1745954405789581201745687529276775304738812) (770046469258297743101141579873838827449085625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (770046469258297743101141579873838827449085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (770046469258297743101141579873838827449085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 770046469258297743101141579873838827449085625 + (1745954405789581201745687529276775304738812 : Int) * 7) * (770046469258297743101141579873838827449085625 : Int) = (111752592871260687359051627511253750654608187 : Int) * 7 * 770046469258297743101141579873838827449085625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082F02LogY ^ 2) * q11EdgeS000G036082F02LogH4)) = N3.frac (111752592871260687359051627511253750654608187) (770046469258297743101141579873838827449085625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (770046469258297743101141579873838827449085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (770046469258297743101141579873838827449085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (111752592871260687359051627511253750654608187 : Int) * 770046469258297743101141579873838827449085625 = (111752592871260687359051627511253750654608187 : Int) * 770046469258297743101141579873838827449085625 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082F02LogY ^ 2) * q11EdgeS000G036082F02LogH4)) = q11EdgeS000G036082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F02LogY ^ 2) 3 2 q11EdgeS000G036082F02LogH4 q11EdgeS000G036082F02LogH3 q11EdgeS000G036082F02LogH4_exact hBridge32
theorem q11EdgeS000G036082F02LogH2_exact : hsum (q11EdgeS000G036082F02LogY ^ 2) 2 4 = q11EdgeS000G036082F02LogH2 := by
  have hBridge1 : q11EdgeS000G036082F02LogY = N3.frac (-17057002937) (120381950535) := rfl
  have hInt2 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17057002937 : Int) * (-17057002937 : Int) * (14491814014611186786225 : Int) = (290941349192826625969 : Int) * 120381950535 * 120381950535 := rfl
  have hBridge6 : (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) = N3.frac (290941349192826625969) (14491814014611186786225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F02LogY ^ 2) = (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) := pow_two q11EdgeS000G036082F02LogY
  have hBridge8 : (q11EdgeS000G036082F02LogY ^ 2) = N3.frac (290941349192826625969) (14491814014611186786225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F02LogH2 = N3.frac (2264387493165613572347078772926438425268594101460584326372613311328) (11159370215099261646047582623633955258935797625763177707958595515625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F02LogH3 = N3.frac (111752592871260687359051627511253750654608187) (770046469258297743101141579873838827449085625) := rfl
  have hInt19 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (770046469258297743101141579873838827449085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11159370215099261646047582623633955258935797625763177707958595515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (290941349192826625969 : Int) * (111752592871260687359051627511253750654608187 : Int) * (11159370215099261646047582623633955258935797625763177707958595515625 : Int) = (32513450145761243137562248199647373481434576307948784780894208203 : Int) * 14491814014611186786225 * 770046469258297743101141579873838827449085625 := rfl
  have hBridge23 : ((q11EdgeS000G036082F02LogY ^ 2) * q11EdgeS000G036082F02LogH3) = N3.frac (32513450145761243137562248199647373481434576307948784780894208203) (11159370215099261646047582623633955258935797625763177707958595515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11159370215099261646047582623633955258935797625763177707958595515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11159370215099261646047582623633955258935797625763177707958595515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11159370215099261646047582623633955258935797625763177707958595515625 + (32513450145761243137562248199647373481434576307948784780894208203 : Int) * 5) * (11159370215099261646047582623633955258935797625763177707958595515625 : Int) = (2264387493165613572347078772926438425268594101460584326372613311328 : Int) * 5 * 11159370215099261646047582623633955258935797625763177707958595515625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082F02LogY ^ 2) * q11EdgeS000G036082F02LogH3)) = N3.frac (2264387493165613572347078772926438425268594101460584326372613311328) (11159370215099261646047582623633955258935797625763177707958595515625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11159370215099261646047582623633955258935797625763177707958595515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11159370215099261646047582623633955258935797625763177707958595515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2264387493165613572347078772926438425268594101460584326372613311328 : Int) * 11159370215099261646047582623633955258935797625763177707958595515625 = (2264387493165613572347078772926438425268594101460584326372613311328 : Int) * 11159370215099261646047582623633955258935797625763177707958595515625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082F02LogY ^ 2) * q11EdgeS000G036082F02LogH3)) = q11EdgeS000G036082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F02LogY ^ 2) 2 3 q11EdgeS000G036082F02LogH3 q11EdgeS000G036082F02LogH2 q11EdgeS000G036082F02LogH3_exact hBridge32
theorem q11EdgeS000G036082F02LogH1_exact : hsum (q11EdgeS000G036082F02LogY ^ 2) 1 5 = q11EdgeS000G036082F02LogH1 := by
  have hBridge1 : q11EdgeS000G036082F02LogY = N3.frac (-17057002937) (120381950535) := rfl
  have hInt2 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17057002937 : Int) * (-17057002937 : Int) * (14491814014611186786225 : Int) = (290941349192826625969 : Int) * 120381950535 * 120381950535 := rfl
  have hBridge6 : (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) = N3.frac (290941349192826625969) (14491814014611186786225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F02LogY ^ 2) = (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) := pow_two q11EdgeS000G036082F02LogY
  have hBridge8 : (q11EdgeS000G036082F02LogY ^ 2) = N3.frac (290941349192826625969) (14491814014611186786225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F02LogH1 = N3.frac (54565309844827010740447085596765064728164540149258679833362576014404996553417028314098707) (161719517677410133941306570270819665924863781604797154017863955671362706567309540522265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F02LogH2 = N3.frac (2264387493165613572347078772926438425268594101460584326372613311328) (11159370215099261646047582623633955258935797625763177707958595515625) := rfl
  have hInt19 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11159370215099261646047582623633955258935797625763177707958595515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161719517677410133941306570270819665924863781604797154017863955671362706567309540522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (290941349192826625969 : Int) * (2264387493165613572347078772926438425268594101460584326372613311328 : Int) * (161719517677410133941306570270819665924863781604797154017863955671362706567309540522265625 : Int) = (658803952356966093344895506491842753209946280992961827407924123950761030980514806676832 : Int) * 14491814014611186786225 * 11159370215099261646047582623633955258935797625763177707958595515625 := rfl
  have hBridge23 : ((q11EdgeS000G036082F02LogY ^ 2) * q11EdgeS000G036082F02LogH2) = N3.frac (658803952356966093344895506491842753209946280992961827407924123950761030980514806676832) (161719517677410133941306570270819665924863781604797154017863955671362706567309540522265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161719517677410133941306570270819665924863781604797154017863955671362706567309540522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (161719517677410133941306570270819665924863781604797154017863955671362706567309540522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 161719517677410133941306570270819665924863781604797154017863955671362706567309540522265625 + (658803952356966093344895506491842753209946280992961827407924123950761030980514806676832 : Int) * 3) * (161719517677410133941306570270819665924863781604797154017863955671362706567309540522265625 : Int) = (54565309844827010740447085596765064728164540149258679833362576014404996553417028314098707 : Int) * 3 * 161719517677410133941306570270819665924863781604797154017863955671362706567309540522265625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082F02LogY ^ 2) * q11EdgeS000G036082F02LogH2)) = N3.frac (54565309844827010740447085596765064728164540149258679833362576014404996553417028314098707) (161719517677410133941306570270819665924863781604797154017863955671362706567309540522265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (161719517677410133941306570270819665924863781604797154017863955671362706567309540522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (161719517677410133941306570270819665924863781604797154017863955671362706567309540522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54565309844827010740447085596765064728164540149258679833362576014404996553417028314098707 : Int) * 161719517677410133941306570270819665924863781604797154017863955671362706567309540522265625 = (54565309844827010740447085596765064728164540149258679833362576014404996553417028314098707 : Int) * 161719517677410133941306570270819665924863781604797154017863955671362706567309540522265625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082F02LogY ^ 2) * q11EdgeS000G036082F02LogH2)) = q11EdgeS000G036082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F02LogY ^ 2) 1 4 q11EdgeS000G036082F02LogH2 q11EdgeS000G036082F02LogH1 q11EdgeS000G036082F02LogH2_exact hBridge32
theorem q11EdgeS000G036082F02LogH0_exact : hsum (q11EdgeS000G036082F02LogY ^ 2) 0 6 = q11EdgeS000G036082F02LogH0 := by
  have hBridge1 : q11EdgeS000G036082F02LogY = N3.frac (-17057002937) (120381950535) := rfl
  have hInt2 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17057002937 : Int) * (-17057002937 : Int) * (14491814014611186786225 : Int) = (290941349192826625969 : Int) * 120381950535 * 120381950535 := rfl
  have hBridge6 : (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) = N3.frac (290941349192826625969) (14491814014611186786225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F02LogY ^ 2) = (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) := pow_two q11EdgeS000G036082F02LogY
  have hBridge8 : (q11EdgeS000G036082F02LogY ^ 2) = N3.frac (290941349192826625969) (14491814014611186786225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F02LogH0 = N3.frac (2359484477579032338324151199941971999260326674712274283327261114711534028637435772313427036103387622423576537708) (2343609172713653742555356984565774165378038620814580443223333524750933466815152268509661483122053685399541015625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F02LogH1 = N3.frac (54565309844827010740447085596765064728164540149258679833362576014404996553417028314098707) (161719517677410133941306570270819665924863781604797154017863955671362706567309540522265625) := rfl
  have hInt19 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (161719517677410133941306570270819665924863781604797154017863955671362706567309540522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2343609172713653742555356984565774165378038620814580443223333524750933466815152268509661483122053685399541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (290941349192826625969 : Int) * (54565309844827010740447085596765064728164540149258679833362576014404996553417028314098707 : Int) * (2343609172713653742555356984565774165378038620814580443223333524750933466815152268509661483122053685399541015625 : Int) = (15875304865378595768794215376197833882288053897693840103927589960600561822283503803765552981333937024035522083 : Int) * 14491814014611186786225 * 161719517677410133941306570270819665924863781604797154017863955671362706567309540522265625 := rfl
  have hBridge23 : ((q11EdgeS000G036082F02LogY ^ 2) * q11EdgeS000G036082F02LogH1) = N3.frac (15875304865378595768794215376197833882288053897693840103927589960600561822283503803765552981333937024035522083) (2343609172713653742555356984565774165378038620814580443223333524750933466815152268509661483122053685399541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2343609172713653742555356984565774165378038620814580443223333524750933466815152268509661483122053685399541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2343609172713653742555356984565774165378038620814580443223333524750933466815152268509661483122053685399541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2343609172713653742555356984565774165378038620814580443223333524750933466815152268509661483122053685399541015625 + (15875304865378595768794215376197833882288053897693840103927589960600561822283503803765552981333937024035522083 : Int) * 1) * (2343609172713653742555356984565774165378038620814580443223333524750933466815152268509661483122053685399541015625 : Int) = (2359484477579032338324151199941971999260326674712274283327261114711534028637435772313427036103387622423576537708 : Int) * 1 * 2343609172713653742555356984565774165378038620814580443223333524750933466815152268509661483122053685399541015625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082F02LogY ^ 2) * q11EdgeS000G036082F02LogH1)) = N3.frac (2359484477579032338324151199941971999260326674712274283327261114711534028637435772313427036103387622423576537708) (2343609172713653742555356984565774165378038620814580443223333524750933466815152268509661483122053685399541015625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2343609172713653742555356984565774165378038620814580443223333524750933466815152268509661483122053685399541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2343609172713653742555356984565774165378038620814580443223333524750933466815152268509661483122053685399541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2359484477579032338324151199941971999260326674712274283327261114711534028637435772313427036103387622423576537708 : Int) * 2343609172713653742555356984565774165378038620814580443223333524750933466815152268509661483122053685399541015625 = (2359484477579032338324151199941971999260326674712274283327261114711534028637435772313427036103387622423576537708 : Int) * 2343609172713653742555356984565774165378038620814580443223333524750933466815152268509661483122053685399541015625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082F02LogY ^ 2) * q11EdgeS000G036082F02LogH1)) = q11EdgeS000G036082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F02LogY ^ 2) 0 5 q11EdgeS000G036082F02LogH1 q11EdgeS000G036082F02LogH0 q11EdgeS000G036082F02LogH1_exact hBridge32
theorem q11EdgeS000G036082F02LogP0_exact : (q11EdgeS000G036082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G036082F02LogP0 := by
  have hBridge1 : q11EdgeS000G036082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G036082F02LogP1_exact : (q11EdgeS000G036082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G036082F02LogP1 := by
  have hBridge1 : q11EdgeS000G036082F02LogP1 = N3.frac (290941349192826625969) (14491814014611186786225) := rfl
  have hBridge2 : q11EdgeS000G036082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082F02LogY = N3.frac (-17057002937) (120381950535) := rfl
  have hInt4 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17057002937 : Int) * (-17057002937 : Int) * (14491814014611186786225 : Int) = (290941349192826625969 : Int) * 120381950535 * 120381950535 := rfl
  have hBridge8 : (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) = N3.frac (290941349192826625969) (14491814014611186786225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F02LogY ^ 2) = (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) := pow_two q11EdgeS000G036082F02LogY
  have hBridge10 : (q11EdgeS000G036082F02LogY ^ 2) = N3.frac (290941349192826625969) (14491814014611186786225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (290941349192826625969 : Int) * (14491814014611186786225 : Int) = (290941349192826625969 : Int) * 1 * 14491814014611186786225 := rfl
  have hBridge15 : (q11EdgeS000G036082F02LogP0 * (q11EdgeS000G036082F02LogY ^ 2)) = N3.frac (290941349192826625969) (14491814014611186786225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (290941349192826625969 : Int) * 14491814014611186786225 = (290941349192826625969 : Int) * 14491814014611186786225 := rfl
  have hBridge19 : (q11EdgeS000G036082F02LogP0 * (q11EdgeS000G036082F02LogY ^ 2)) = q11EdgeS000G036082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F02LogY ^ 2) 0 q11EdgeS000G036082F02LogP0 q11EdgeS000G036082F02LogP1 q11EdgeS000G036082F02LogP0_exact hBridge19
theorem q11EdgeS000G036082F02LogP2_exact : (q11EdgeS000G036082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G036082F02LogP2 := by
  have hBridge1 : q11EdgeS000G036082F02LogP2 = N3.frac (84646868670142278402260692044588625188961) (210012673434081202663947703601956043849750625) := rfl
  have hBridge2 : q11EdgeS000G036082F02LogP1 = N3.frac (290941349192826625969) (14491814014611186786225) := rfl
  have hBridge3 : q11EdgeS000G036082F02LogY = N3.frac (-17057002937) (120381950535) := rfl
  have hInt4 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17057002937 : Int) * (-17057002937 : Int) * (14491814014611186786225 : Int) = (290941349192826625969 : Int) * 120381950535 * 120381950535 := rfl
  have hBridge8 : (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) = N3.frac (290941349192826625969) (14491814014611186786225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F02LogY ^ 2) = (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) := pow_two q11EdgeS000G036082F02LogY
  have hBridge10 : (q11EdgeS000G036082F02LogY ^ 2) = N3.frac (290941349192826625969) (14491814014611186786225) := hBridge9.trans hBridge8
  have hInt11 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210012673434081202663947703601956043849750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (290941349192826625969 : Int) * (290941349192826625969 : Int) * (210012673434081202663947703601956043849750625 : Int) = (84646868670142278402260692044588625188961 : Int) * 14491814014611186786225 * 14491814014611186786225 := rfl
  have hBridge15 : (q11EdgeS000G036082F02LogP1 * (q11EdgeS000G036082F02LogY ^ 2)) = N3.frac (84646868670142278402260692044588625188961) (210012673434081202663947703601956043849750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210012673434081202663947703601956043849750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210012673434081202663947703601956043849750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84646868670142278402260692044588625188961 : Int) * 210012673434081202663947703601956043849750625 = (84646868670142278402260692044588625188961 : Int) * 210012673434081202663947703601956043849750625 := rfl
  have hBridge19 : (q11EdgeS000G036082F02LogP1 * (q11EdgeS000G036082F02LogY ^ 2)) = q11EdgeS000G036082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F02LogY ^ 2) 1 q11EdgeS000G036082F02LogP1 q11EdgeS000G036082F02LogP2 q11EdgeS000G036082F02LogP1_exact hBridge19
theorem q11EdgeS000G036082F02LogP3_exact : (q11EdgeS000G036082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G036082F02LogP3 := by
  have hBridge1 : q11EdgeS000G036082F02LogP3 = N3.frac (24627274175839200584791879948612372151444677948172714694728209) (3043464604117980448922067988263805979709762988844503011261435140625) := rfl
  have hBridge2 : q11EdgeS000G036082F02LogP2 = N3.frac (84646868670142278402260692044588625188961) (210012673434081202663947703601956043849750625) := rfl
  have hBridge3 : q11EdgeS000G036082F02LogY = N3.frac (-17057002937) (120381950535) := rfl
  have hInt4 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17057002937 : Int) * (-17057002937 : Int) * (14491814014611186786225 : Int) = (290941349192826625969 : Int) * 120381950535 * 120381950535 := rfl
  have hBridge8 : (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) = N3.frac (290941349192826625969) (14491814014611186786225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F02LogY ^ 2) = (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) := pow_two q11EdgeS000G036082F02LogY
  have hBridge10 : (q11EdgeS000G036082F02LogY ^ 2) = N3.frac (290941349192826625969) (14491814014611186786225) := hBridge9.trans hBridge8
  have hInt11 : (210012673434081202663947703601956043849750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3043464604117980448922067988263805979709762988844503011261435140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84646868670142278402260692044588625188961 : Int) * (290941349192826625969 : Int) * (3043464604117980448922067988263805979709762988844503011261435140625 : Int) = (24627274175839200584791879948612372151444677948172714694728209 : Int) * 210012673434081202663947703601956043849750625 * 14491814014611186786225 := rfl
  have hBridge15 : (q11EdgeS000G036082F02LogP2 * (q11EdgeS000G036082F02LogY ^ 2)) = N3.frac (24627274175839200584791879948612372151444677948172714694728209) (3043464604117980448922067988263805979709762988844503011261435140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3043464604117980448922067988263805979709762988844503011261435140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3043464604117980448922067988263805979709762988844503011261435140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24627274175839200584791879948612372151444677948172714694728209 : Int) * 3043464604117980448922067988263805979709762988844503011261435140625 = (24627274175839200584791879948612372151444677948172714694728209 : Int) * 3043464604117980448922067988263805979709762988844503011261435140625 := rfl
  have hBridge19 : (q11EdgeS000G036082F02LogP2 * (q11EdgeS000G036082F02LogY ^ 2)) = q11EdgeS000G036082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F02LogY ^ 2) 2 q11EdgeS000G036082F02LogP2 q11EdgeS000G036082F02LogP3 q11EdgeS000G036082F02LogP2_exact hBridge19
theorem q11EdgeS000G036082F02LogP4_exact : (q11EdgeS000G036082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G036082F02LogP4 := by
  have hBridge1 : q11EdgeS000G036082F02LogP4 = N3.frac (7165092375660314411361496704346964136390775726524376435984310738265647372956259521) (44105323002930036529447246437496272524962849528581042004871987910371647245629874687890625) := rfl
  have hBridge2 : q11EdgeS000G036082F02LogP3 = N3.frac (24627274175839200584791879948612372151444677948172714694728209) (3043464604117980448922067988263805979709762988844503011261435140625) := rfl
  have hBridge3 : q11EdgeS000G036082F02LogY = N3.frac (-17057002937) (120381950535) := rfl
  have hInt4 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17057002937 : Int) * (-17057002937 : Int) * (14491814014611186786225 : Int) = (290941349192826625969 : Int) * 120381950535 * 120381950535 := rfl
  have hBridge8 : (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) = N3.frac (290941349192826625969) (14491814014611186786225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F02LogY ^ 2) = (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) := pow_two q11EdgeS000G036082F02LogY
  have hBridge10 : (q11EdgeS000G036082F02LogY ^ 2) = N3.frac (290941349192826625969) (14491814014611186786225) := hBridge9.trans hBridge8
  have hInt11 : (3043464604117980448922067988263805979709762988844503011261435140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44105323002930036529447246437496272524962849528581042004871987910371647245629874687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24627274175839200584791879948612372151444677948172714694728209 : Int) * (290941349192826625969 : Int) * (44105323002930036529447246437496272524962849528581042004871987910371647245629874687890625 : Int) = (7165092375660314411361496704346964136390775726524376435984310738265647372956259521 : Int) * 3043464604117980448922067988263805979709762988844503011261435140625 * 14491814014611186786225 := rfl
  have hBridge15 : (q11EdgeS000G036082F02LogP3 * (q11EdgeS000G036082F02LogY ^ 2)) = N3.frac (7165092375660314411361496704346964136390775726524376435984310738265647372956259521) (44105323002930036529447246437496272524962849528581042004871987910371647245629874687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44105323002930036529447246437496272524962849528581042004871987910371647245629874687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44105323002930036529447246437496272524962849528581042004871987910371647245629874687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7165092375660314411361496704346964136390775726524376435984310738265647372956259521 : Int) * 44105323002930036529447246437496272524962849528581042004871987910371647245629874687890625 = (7165092375660314411361496704346964136390775726524376435984310738265647372956259521 : Int) * 44105323002930036529447246437496272524962849528581042004871987910371647245629874687890625 := rfl
  have hBridge19 : (q11EdgeS000G036082F02LogP3 * (q11EdgeS000G036082F02LogY ^ 2)) = q11EdgeS000G036082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F02LogY ^ 2) 3 q11EdgeS000G036082F02LogP3 q11EdgeS000G036082F02LogP4 q11EdgeS000G036082F02LogP3_exact hBridge19
theorem q11EdgeS000G036082F02LogP5_exact : (q11EdgeS000G036082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G036082F02LogP5 := by
  have hBridge1 : q11EdgeS000G036082F02LogP5 = N3.frac (2084621642865847228160439864218303638953290510959938374309367676408697326126020504780517929453162100849) (639166138012814657060551904881574772375828714767612848151818234022981854585950618684453131760560096018056640625) := rfl
  have hBridge2 : q11EdgeS000G036082F02LogP4 = N3.frac (7165092375660314411361496704346964136390775726524376435984310738265647372956259521) (44105323002930036529447246437496272524962849528581042004871987910371647245629874687890625) := rfl
  have hBridge3 : q11EdgeS000G036082F02LogY = N3.frac (-17057002937) (120381950535) := rfl
  have hInt4 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17057002937 : Int) * (-17057002937 : Int) * (14491814014611186786225 : Int) = (290941349192826625969 : Int) * 120381950535 * 120381950535 := rfl
  have hBridge8 : (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) = N3.frac (290941349192826625969) (14491814014611186786225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F02LogY ^ 2) = (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) := pow_two q11EdgeS000G036082F02LogY
  have hBridge10 : (q11EdgeS000G036082F02LogY ^ 2) = N3.frac (290941349192826625969) (14491814014611186786225) := hBridge9.trans hBridge8
  have hInt11 : (44105323002930036529447246437496272524962849528581042004871987910371647245629874687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (639166138012814657060551904881574772375828714767612848151818234022981854585950618684453131760560096018056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7165092375660314411361496704346964136390775726524376435984310738265647372956259521 : Int) * (290941349192826625969 : Int) * (639166138012814657060551904881574772375828714767612848151818234022981854585950618684453131760560096018056640625 : Int) = (2084621642865847228160439864218303638953290510959938374309367676408697326126020504780517929453162100849 : Int) * 44105323002930036529447246437496272524962849528581042004871987910371647245629874687890625 * 14491814014611186786225 := rfl
  have hBridge15 : (q11EdgeS000G036082F02LogP4 * (q11EdgeS000G036082F02LogY ^ 2)) = N3.frac (2084621642865847228160439864218303638953290510959938374309367676408697326126020504780517929453162100849) (639166138012814657060551904881574772375828714767612848151818234022981854585950618684453131760560096018056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (639166138012814657060551904881574772375828714767612848151818234022981854585950618684453131760560096018056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (639166138012814657060551904881574772375828714767612848151818234022981854585950618684453131760560096018056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2084621642865847228160439864218303638953290510959938374309367676408697326126020504780517929453162100849 : Int) * 639166138012814657060551904881574772375828714767612848151818234022981854585950618684453131760560096018056640625 = (2084621642865847228160439864218303638953290510959938374309367676408697326126020504780517929453162100849 : Int) * 639166138012814657060551904881574772375828714767612848151818234022981854585950618684453131760560096018056640625 := rfl
  have hBridge19 : (q11EdgeS000G036082F02LogP4 * (q11EdgeS000G036082F02LogY ^ 2)) = q11EdgeS000G036082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F02LogY ^ 2) 4 q11EdgeS000G036082F02LogP4 q11EdgeS000G036082F02LogP5 q11EdgeS000G036082F02LogP4_exact hBridge19
theorem q11EdgeS000G036082F02LogP6_exact : (q11EdgeS000G036082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G036082F02LogP6 := by
  have hBridge1 : q11EdgeS000G036082F02LogP6 = N3.frac (606502633331956376404684183237838632828819271599701523597103307157584235027555854145937402947527321157445322425736380347681) (9262676796519015456530607139852614520674266217878319286222862977771908755699250575859205575444174638936032022946390176503613525390625) := rfl
  have hBridge2 : q11EdgeS000G036082F02LogP5 = N3.frac (2084621642865847228160439864218303638953290510959938374309367676408697326126020504780517929453162100849) (639166138012814657060551904881574772375828714767612848151818234022981854585950618684453131760560096018056640625) := rfl
  have hBridge3 : q11EdgeS000G036082F02LogY = N3.frac (-17057002937) (120381950535) := rfl
  have hInt4 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17057002937 : Int) * (-17057002937 : Int) * (14491814014611186786225 : Int) = (290941349192826625969 : Int) * 120381950535 * 120381950535 := rfl
  have hBridge8 : (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) = N3.frac (290941349192826625969) (14491814014611186786225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F02LogY ^ 2) = (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) := pow_two q11EdgeS000G036082F02LogY
  have hBridge10 : (q11EdgeS000G036082F02LogY ^ 2) = N3.frac (290941349192826625969) (14491814014611186786225) := hBridge9.trans hBridge8
  have hInt11 : (639166138012814657060551904881574772375828714767612848151818234022981854585950618684453131760560096018056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9262676796519015456530607139852614520674266217878319286222862977771908755699250575859205575444174638936032022946390176503613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2084621642865847228160439864218303638953290510959938374309367676408697326126020504780517929453162100849 : Int) * (290941349192826625969 : Int) * (9262676796519015456530607139852614520674266217878319286222862977771908755699250575859205575444174638936032022946390176503613525390625 : Int) = (606502633331956376404684183237838632828819271599701523597103307157584235027555854145937402947527321157445322425736380347681 : Int) * 639166138012814657060551904881574772375828714767612848151818234022981854585950618684453131760560096018056640625 * 14491814014611186786225 := rfl
  have hBridge15 : (q11EdgeS000G036082F02LogP5 * (q11EdgeS000G036082F02LogY ^ 2)) = N3.frac (606502633331956376404684183237838632828819271599701523597103307157584235027555854145937402947527321157445322425736380347681) (9262676796519015456530607139852614520674266217878319286222862977771908755699250575859205575444174638936032022946390176503613525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9262676796519015456530607139852614520674266217878319286222862977771908755699250575859205575444174638936032022946390176503613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9262676796519015456530607139852614520674266217878319286222862977771908755699250575859205575444174638936032022946390176503613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (606502633331956376404684183237838632828819271599701523597103307157584235027555854145937402947527321157445322425736380347681 : Int) * 9262676796519015456530607139852614520674266217878319286222862977771908755699250575859205575444174638936032022946390176503613525390625 = (606502633331956376404684183237838632828819271599701523597103307157584235027555854145937402947527321157445322425736380347681 : Int) * 9262676796519015456530607139852614520674266217878319286222862977771908755699250575859205575444174638936032022946390176503613525390625 := rfl
  have hBridge19 : (q11EdgeS000G036082F02LogP5 * (q11EdgeS000G036082F02LogY ^ 2)) = q11EdgeS000G036082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F02LogY ^ 2) 5 q11EdgeS000G036082F02LogP5 q11EdgeS000G036082F02LogP6 q11EdgeS000G036082F02LogP5_exact hBridge19
def q11EdgeS000G036082F02LogPositive : QI := ⟨((3496925167405 : Rat) / 1099511627776), ((3496925167449 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G036082F02LogPositive_exact : logPos q11EdgeS000G036082F02LogArgument q11EdgeS000G036082F02LogK = q11EdgeS000G036082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G036082F02LogArgument q11EdgeS000G036082F02LogK q11EdgeS000G036082F02LogDown q11EdgeS000G036082F02LogUp q11EdgeS000G036082F02LogY q11EdgeS000G036082F02LogH0 q11EdgeS000G036082F02LogP6 q11EdgeS000G036082F02LogPositive
    q11EdgeS000G036082F02LogDown_exact q11EdgeS000G036082F02LogUp_exact q11EdgeS000G036082F02LogY_exact q11EdgeS000G036082F02LogH0_exact q11EdgeS000G036082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F02LogDown = N3.frac (51662473799) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G036082F02LogUp = N3.frac (826599580785) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G036082F02LogY = N3.frac (-17057002937) (120381950535) := rfl
  have hBridge7 : q11EdgeS000G036082F02LogH0 = N3.frac (2359484477579032338324151199941971999260326674712274283327261114711534028637435772313427036103387622423576537708) (2343609172713653742555356984565774165378038620814580443223333524750933466815152268509661483122053685399541015625) := rfl
  have hBridge8 : q11EdgeS000G036082F02LogP6 = N3.frac (606502633331956376404684183237838632828819271599701523597103307157584235027555854145937402947527321157445322425736380347681) (9262676796519015456530607139852614520674266217878319286222862977771908755699250575859205575444174638936032022946390176503613525390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (51662473799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51662473798 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G036082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (120381950535 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120381950534 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-17057002937 : Int) * 1 < (0 : Int) * 120381950535 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17057002936 rfl
  have hBridge16 : q11EdgeS000G036082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G036082F02LogY) = N3.frac (17057002937) (120381950535) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-17057002937) (120381950535))
  have hInt18 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2343609172713653742555356984565774165378038620814580443223333524750933466815152268509661483122053685399541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (282128243502987336555416609015263784030519954826220444322889712334374070797217724376223106830793804123381998254672412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-17057002937 : Int) * (2359484477579032338324151199941971999260326674712274283327261114711534028637435772313427036103387622423576537708 : Int) * (282128243502987336555416609015263784030519954826220444322889712334374070797217724376223106830793804123381998254672412109375 : Int) = (-40245733663871465244413024675442290620955153918146706080662662965800529834244184076498988239350687711328392061729647248396 : Int) * 120381950535 * 2343609172713653742555356984565774165378038620814580443223333524750933466815152268509661483122053685399541015625 := rfl
  have hBridge22 : (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogH0) = N3.frac (-40245733663871465244413024675442290620955153918146706080662662965800529834244184076498988239350687711328392061729647248396) (282128243502987336555416609015263784030519954826220444322889712334374070797217724376223106830793804123381998254672412109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (282128243502987336555416609015263784030519954826220444322889712334374070797217724376223106830793804123381998254672412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (282128243502987336555416609015263784030519954826220444322889712334374070797217724376223106830793804123381998254672412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-40245733663871465244413024675442290620955153918146706080662662965800529834244184076498988239350687711328392061729647248396 : Int) * (282128243502987336555416609015263784030519954826220444322889712334374070797217724376223106830793804123381998254672412109375 : Int) = (-80491467327742930488826049350884581241910307836293412161325325931601059668488368152997976478701375422656784123459294496792 : Int) * 1 * 282128243502987336555416609015263784030519954826220444322889712334374070797217724376223106830793804123381998254672412109375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogH0)) = N3.frac (-80491467327742930488826049350884581241910307836293412161325325931601059668488368152997976478701375422656784123459294496792) (282128243502987336555416609015263784030519954826220444322889712334374070797217724376223106830793804123381998254672412109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9262676796519015456530607139852614520674266217878319286222862977771908755699250575859205575444174638936032022946390176503613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1115059099940244378874967991423255268418232250688049364963017197976220724341120582159653150707516842038298892015508327184667922662331185302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17057002937 : Int) * (606502633331956376404684183237838632828819271599701523597103307157584235027555854145937402947527321157445322425736380347681 : Int) * (1115059099940244378874967991423255268418232250688049364963017197976220724341120582159653150707516842038298892015508327184667922662331185302734375 : Int) = (10345117198041414008290575614045259729693234933918309576319165914879327418689918480098797908694125973870287104032697403978143898139097 : Int) * 120381950535 * 9262676796519015456530607139852614520674266217878319286222862977771908755699250575859205575444174638936032022946390176503613525390625 := rfl
  have hBridge32 : ((-q11EdgeS000G036082F02LogY) * q11EdgeS000G036082F02LogP6) = N3.frac (10345117198041414008290575614045259729693234933918309576319165914879327418689918480098797908694125973870287104032697403978143898139097) (1115059099940244378874967991423255268418232250688049364963017197976220724341120582159653150707516842038298892015508327184667922662331185302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (120381950535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-17057002937 : Int) * (-17057002937 : Int) * (14491814014611186786225 : Int) = (290941349192826625969 : Int) * 120381950535 * 120381950535 := rfl
  have hBridge37 : (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) = N3.frac (290941349192826625969) (14491814014611186786225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G036082F02LogY ^ 2) = (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogY) := pow_two q11EdgeS000G036082F02LogY
  have hBridge39 : (q11EdgeS000G036082F02LogY ^ 2) = N3.frac (290941349192826625969) (14491814014611186786225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 14491814014611186786225 - (290941349192826625969 : Int) * 1) * (14491814014611186786225 : Int) = (14200872665418360160256 : Int) * 1 * 14491814014611186786225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G036082F02LogY ^ 2)) = N3.frac (14200872665418360160256) (14491814014611186786225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1115059099940244378874967991423255268418232250688049364963017197976220724341120582159653150707516842038298892015508327184667922662331185302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14491814014611186786225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1092672889446563981098806696433067655811621146345226373166867931477263749271874477162905270159205868137320221055437763283682370099609600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14200872665418360160256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10345117198041414008290575614045259729693234933918309576319165914879327418689918480098797908694125973870287104032697403978143898139097 : Int) * 14491814014611186786225 * (1092672889446563981098806696433067655811621146345226373166867931477263749271874477162905270159205868137320221055437763283682370099609600000000000 : Int) = (10345117198041414008290575614045259729693234933918309576319165914879327418689918480098797908694125973870287104032697403978143898139097 : Int) * 1115059099940244378874967991423255268418232250688049364963017197976220724341120582159653150707516842038298892015508327184667922662331185302734375 * (14200872665418360160256 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G036082F02LogY) * q11EdgeS000G036082F02LogP6) / ((1 : Rat) - (q11EdgeS000G036082F02LogY ^ 2))) = N3.frac (10345117198041414008290575614045259729693234933918309576319165914879327418689918480098797908694125973870287104032697403978143898139097) (1092672889446563981098806696433067655811621146345226373166867931477263749271874477162905270159205868137320221055437763283682370099609600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1092672889446563981098806696433067655811621146345226373166867931477263749271874477162905270159205868137320221055437763283682370099609600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (546336444723281990549403348216533827905810573172613186583433965738631874635937238581452635079602934068660110527718881641841185049804800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10345117198041414008290575614045259729693234933918309576319165914879327418689918480098797908694125973870287104032697403978143898139097 : Int) * (546336444723281990549403348216533827905810573172613186583433965738631874635937238581452635079602934068660110527718881641841185049804800000000000 : Int) = (10345117198041414008290575614045259729693234933918309576319165914879327418689918480098797908694125973870287104032697403978143898139097 : Int) * 1 * 1092672889446563981098806696433067655811621146345226373166867931477263749271874477162905270159205868137320221055437763283682370099609600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G036082F02LogY) * q11EdgeS000G036082F02LogP6) / ((1 : Rat) - (q11EdgeS000G036082F02LogY ^ 2)))) = N3.frac (10345117198041414008290575614045259729693234933918309576319165914879327418689918480098797908694125973870287104032697403978143898139097) (546336444723281990549403348216533827905810573172613186583433965738631874635937238581452635079602934068660110527718881641841185049804800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G036082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G036082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G036082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G036082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((826599580785 : Int) * 68719476736 - (51662473799 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS000G036082F02LogUp - q11EdgeS000G036082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826599580784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (51662473799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (826599580784 : Int) = (1 : Int) * 1099511627776 * (51662473799 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G036082F02LogUp - q11EdgeS000G036082F02LogDown) / q11EdgeS000G036082F02LogDown) = N3.frac (1) (826599580784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (282128243502987336555416609015263784030519954826220444322889712334374070797217724376223106830793804123381998254672412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (546336444723281990549403348216533827905810573172613186583433965738631874635937238581452635079602934068660110527718881641841185049804800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1201940178391220379208687366076374421392783260979749010483554724624990124199061924879195797175126454951052243160981539612050607109570560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-80491467327742930488826049350884581241910307836293412161325325931601059668488368152997976478701375422656784123459294496792 : Int) * 546336444723281990549403348216533827905810573172613186583433965738631874635937238581452635079602934068660110527718881641841185049804800000000000 - (10345117198041414008290575614045259729693234933918309576319165914879327418689918480098797908694125973870287104032697403978143898139097 : Int) * 282128243502987336555416609015263784030519954826220444322889712334374070797217724376223106830793804123381998254672412109375) * (1201940178391220379208687366076374421392783260979749010483554724624990124199061924879195797175126454951052243160981539612050607109570560000000000 : Int) = (-342914723474947138104563126610537519676487355740688954726014299783643646196744464618697934829356398530321909140983449348528275266387096575275639 : Int) * 282128243502987336555416609015263784030519954826220444322889712334374070797217724376223106830793804123381998254672412109375 * 546336444723281990549403348216533827905810573172613186583433965738631874635937238581452635079602934068660110527718881641841185049804800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082F02LogY) * q11EdgeS000G036082F02LogP6) / ((1 : Rat) - (q11EdgeS000G036082F02LogY ^ 2))))) = N3.frac (-342914723474947138104563126610537519676487355740688954726014299783643646196744464618697934829356398530321909140983449348528275266387096575275639) (1201940178391220379208687366076374421392783260979749010483554724624990124199061924879195797175126454951052243160981539612050607109570560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G036082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1201940178391220379208687366076374421392783260979749010483554724624990124199061924879195797175126454951052243160981539612050607109570560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11737697054601761515709837559339593958913899033005361430503464107665919181631464110148396456788344286631369562118960347773931710054400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-342914723474947138104563126610537519676487355740688954726014299783643646196744464618697934829356398530321909140983449348528275266387096575275639 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1201940178391220379208687366076374421392783260979749010483554724624990124199061924879195797175126454951052243160981539612050607109570560000000000) * (11737697054601761515709837559339593958913899033005361430503464107665919181631464110148396456788344286631369562118960347773931710054400000000000000000000 : Int) = (37330981501884896488091588207402520102016413241772736325165398244090496091175437662932607878005102035254232221932676280808264044018754135732268527402049 : Int) * 1201940178391220379208687366076374421392783260979749010483554724624990124199061924879195797175126454951052243160981539612050607109570560000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082F02LogY) * q11EdgeS000G036082F02LogP6) / ((1 : Rat) - (q11EdgeS000G036082F02LogY ^ 2))))) + ((q11EdgeS000G036082F02LogK : Rat) * L2.lo)) = N3.frac (37330981501884896488091588207402520102016413241772736325165398244090496091175437662932607878005102035254232221932676280808264044018754135732268527402049) (11737697054601761515709837559339593958913899033005361430503464107665919181631464110148396456788344286631369562118960347773931710054400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (282128243502987336555416609015263784030519954826220444322889712334374070797217724376223106830793804123381998254672412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (546336444723281990549403348216533827905810573172613186583433965738631874635937238581452635079602934068660110527718881641841185049804800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6009700891956101896043436830381872106963916304898745052417773623124950620995309624395978985875632274755261215804907698060253035547852800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-80491467327742930488826049350884581241910307836293412161325325931601059668488368152997976478701375422656784123459294496792 : Int) * 546336444723281990549403348216533827905810573172613186583433965738631874635937238581452635079602934068660110527718881641841185049804800000000000 + (10345117198041414008290575614045259729693234933918309576319165914879327418689918480098797908694125973870287104032697403978143898139097 : Int) * 282128243502987336555416609015263784030519954826220444322889712334374070797217724376223106830793804123381998254672412109375) * (6009700891956101896043436830381872106963916304898745052417773623124950620995309624395978985875632274755261215804907698060253035547852800000000000 : Int) = (-1714573617147143112165904524870294934873441064650193605083868688239196580856377119882311467584608438660338774279770930453922033444416317117318061 : Int) * 282128243502987336555416609015263784030519954826220444322889712334374070797217724376223106830793804123381998254672412109375 * 546336444723281990549403348216533827905810573172613186583433965738631874635937238581452635079602934068660110527718881641841185049804800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082F02LogY) * q11EdgeS000G036082F02LogP6) / ((1 : Rat) - (q11EdgeS000G036082F02LogY ^ 2))))) = N3.frac (-1714573617147143112165904524870294934873441064650193605083868688239196580856377119882311467584608438660338774279770930453922033444416317117318061) (6009700891956101896043436830381872106963916304898745052417773623124950620995309624395978985875632274755261215804907698060253035547852800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6009700891956101896043436830381872106963916304898745052417773623124950620995309624395978985875632274755261215804907698060253035547852800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826599580784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6009700891956101896043436830381872106963916304898745052417773623124950620995309624395978985875632274755261215804907698060253035547852800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1714573617147143112165904524870294934873441064650193605083868688239196580856377119882311467584608438660338774279770930453922033444416317117318061 : Int) * 826599580784 + (1 : Int) * 6009700891956101896043436830381872106963916304898745052417773623124950620995309624395978985875632274755261215804907698060253035547852800000000000) * (6009700891956101896043436830381872106963916304898745052417773623124950620995309624395978985875632274755261215804907698060253035547852800000000000 : Int) = (-1714573617139872722691164994337448977109186404346847863452744603209276179784231213178084834940683917197312132713194796665408350909197117117318061 : Int) * 6009700891956101896043436830381872106963916304898745052417773623124950620995309624395978985875632274755261215804907698060253035547852800000000000 * 826599580784 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082F02LogY) * q11EdgeS000G036082F02LogP6) / ((1 : Rat) - (q11EdgeS000G036082F02LogY ^ 2))))) + ((q11EdgeS000G036082F02LogUp - q11EdgeS000G036082F02LogDown) / q11EdgeS000G036082F02LogDown)) = N3.frac (-1714573617139872722691164994337448977109186404346847863452744603209276179784231213178084834940683917197312132713194796665408350909197117117318061) (6009700891956101896043436830381872106963916304898745052417773623124950620995309624395978985875632274755261215804907698060253035547852800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G036082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6009700891956101896043436830381872106963916304898745052417773623124950620995309624395978985875632274755261215804907698060253035547852800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11737697054601761515709837559339593958913899033005361430503464107665919181631464110148396456788344286631369562118960347773931710054400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1714573617139872722691164994337448977109186404346847863452744603209276179784231213178084834940683917197312132713194796665408350909197117117318061 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 6009700891956101896043436830381872106963916304898745052417773623124950620995309624395978985875632274755261215804907698060253035547852800000000000) * (11737697054601761515709837559339593958913899033005361430503464107665919181631464110148396456788344286631369562118960347773931710054400000000000000000000 : Int) = (37330981502343613222196469346416229341769279566984662635150059332437050342076961057524462550487669659426648838966075912548516644608134808094302510171071 : Int) * 6009700891956101896043436830381872106963916304898745052417773623124950620995309624395978985875632274755261215804907698060253035547852800000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082F02LogY) * q11EdgeS000G036082F02LogP6) / ((1 : Rat) - (q11EdgeS000G036082F02LogY ^ 2))))) + ((q11EdgeS000G036082F02LogUp - q11EdgeS000G036082F02LogDown) / q11EdgeS000G036082F02LogDown)) + ((q11EdgeS000G036082F02LogK : Rat) * L2.hi)) = N3.frac (37330981502343613222196469346416229341769279566984662635150059332437050342076961057524462550487669659426648838966075912548516644608134808094302510171071) (11737697054601761515709837559339593958913899033005361430503464107665919181631464110148396456788344286631369562118960347773931710054400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11737697054601761515709837559339593958913899033005361430503464107665919181631464110148396456788344286631369562118960347773931710054400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3496925167405 : Int) * 11737697054601761515709837559339593958913899033005361430503464107665919181631464110148396456788344286631369562118960347773931710054400000000000000000000 ≤ (37330981501884896488091588207402520102016413241772736325165398244090496091175437662932607878005102035254232221932676280808264044018754135732268527402049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 767435879337705095264544192915035357081216114394957659180151819862539564318266687221273234174098793039225531646903714852234793686614292961356387713024 rfl
  have hInt115 : (37330981501884896488091588207402520102016413241772736325165398244090496091175437662932607878005102035254232221932676280808264044018754135732268527402049 : Int) * 1099511627776 < ((3496925167405 : Int)+1) * 11737697054601761515709837559339593958913899033005361430503464107665919181631464110148396456788344286631369562118960347773931710054400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10970261175264056420445293366424558601832682918610403771323312287803379617313197422927123222614245493592144030472056632921696916367785707038643612286975 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082F02LogY) * q11EdgeS000G036082F02LogP6) / ((1 : Rat) - (q11EdgeS000G036082F02LogY ^ 2))))) + ((q11EdgeS000G036082F02LogK : Rat) * L2.lo))) = N3.frac (3496925167405) 1099511627776 := root129_rdn_cert (3496925167405 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11737697054601761515709837559339593958913899033005361430503464107665919181631464110148396456788344286631369562118960347773931710054400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3496925167449 : Int)-1) * 11737697054601761515709837559339593958913899033005361430503464107665919181631464110148396456788344286631369562118960347773931710054400000000000000000000 < (37330981502343613222196469346416229341769279566984662635150059332437050342076961057524462550487669659426648838966075912548516644608134808094302510171071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410845535210395383705914521557996319284042954960290987138803999654317820000596042979509030086093941914771614375701256020291309840733469557071435268095 rfl
  have hInt119 : (37330981502343613222196469346416229341769279566984662635150059332437050342076961057524462550487669659426648838966075912548516644608134808094302510171071 : Int) * 1099511627776 ≤ (3496925167449 : Int) * 11737697054601761515709837559339593958913899033005361430503464107665919181631464110148396456788344286631369562118960347773931710054400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11326851519391366132003923037781597639629856078045070443364660108011601361630868067168887426702250344716597947743259091753640400213666530442928564731904 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082F02LogY) * q11EdgeS000G036082F02LogP6) / ((1 : Rat) - (q11EdgeS000G036082F02LogY ^ 2))))) + ((q11EdgeS000G036082F02LogUp - q11EdgeS000G036082F02LogDown) / q11EdgeS000G036082F02LogDown)) + ((q11EdgeS000G036082F02LogK : Rat) * L2.hi))) = N3.frac (3496925167449) 1099511627776 := root129_rup_cert (3496925167449 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G036082F02LogPositive.lo = N3.frac (3496925167405) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G036082F02LogPositive.hi = N3.frac (3496925167449) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3496925167405 : Int) * 1099511627776 = (3496925167405 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082F02LogY) * q11EdgeS000G036082F02LogP6) / ((1 : Rat) - (q11EdgeS000G036082F02LogY ^ 2))))) + ((q11EdgeS000G036082F02LogK : Rat) * L2.lo))) = q11EdgeS000G036082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3496925167449 : Int) * 1099511627776 = (3496925167449 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G036082F02LogY * q11EdgeS000G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082F02LogY) * q11EdgeS000G036082F02LogP6) / ((1 : Rat) - (q11EdgeS000G036082F02LogY ^ 2))))) + ((q11EdgeS000G036082F02LogUp - q11EdgeS000G036082F02LogDown) / q11EdgeS000G036082F02LogDown)) + ((q11EdgeS000G036082F02LogK : Rat) * L2.hi))) = q11EdgeS000G036082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G036082F02LogValue : QI := ⟨((3496925167405 : Rat) / 1099511627776), ((3496925167449 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G036082F02LogValue_exact : logI q11EdgeS000G036082F02LogArgument = q11EdgeS000G036082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G036082F02LogArgument q11EdgeS000G036082F02LogK q11EdgeS000G036082F02LogPositive q11EdgeS000G036082F02LogValue q11EdgeS000G036082F02LogK_exact q11EdgeS000G036082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F02LogArgument = N3.frac (963798288021532615781703035324796167255401) (40062755638585110169598444740410025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40062755638585110169598444740410025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40062755638585110169598444740410024999999 rfl
  have hInt7 : (0 : Int) * 40062755638585110169598444740410025000000 < (963798288021532615781703035324796167255401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 963798288021532615781703035324796167255400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G036082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082F02LogPositive.lo = N3.frac (3496925167405) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G036082F02LogPositive.hi = N3.frac (3496925167449) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G036082F02LogValue.lo = N3.frac (3496925167405) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G036082F02LogValue.hi = N3.frac (3496925167449) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3496925167405 : Int) * 1099511627776 = (3496925167405 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G036082F02LogPositive.lo = q11EdgeS000G036082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3496925167449 : Int) * 1099511627776 = (3496925167449 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G036082F02LogPositive.hi = q11EdgeS000G036082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G036082F02AtanMagnitude : Rat := ((981648513516133982701 : Rat) / 12825128970000000000)
def q11EdgeS000G036082F02AtanReduced : Rat := ((12825128970000000000 : Rat) / 981648513516133982701)
def q11EdgeS000G036082F02AtanRatio : Rat := ((12825128970000000000 : Rat) / 981648513516133982701)
def q11EdgeS000G036082F02AtanDown : Rat := ((14364997487 : Rat) / 1099511627776)
def q11EdgeS000G036082F02AtanUp : Rat := ((897812343 : Rat) / 68719476736)
def q11EdgeS000G036082F02AtanIndex : Nat := 0
theorem q11EdgeS000G036082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G036082F02AtanArgument = q11EdgeS000G036082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G036082F02AtanArgument = N3.frac (981648513516133982701) (12825128970000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt5 : (0 : Int) * 12825128970000000000 ≤ (981648513516133982701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 981648513516133982701 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G036082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G036082F02AtanMagnitude = N3.frac (981648513516133982701) (12825128970000000000) := rfl
  have hInt8 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (981648513516133982701 : Int) * 12825128970000000000 = (981648513516133982701 : Int) * 12825128970000000000 := rfl
  have hBridge11 : q11EdgeS000G036082F02AtanArgument = q11EdgeS000G036082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G036082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G036082F02AtanMagnitude = q11EdgeS000G036082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G036082F02AtanMagnitude = N3.frac (981648513516133982701) (12825128970000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt5 : (1 : Int) * 12825128970000000000 < (981648513516133982701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 968823384546133982700 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G036082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (981648513516133982701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (981648513516133982701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12825128970000000000 * (981648513516133982701 : Int) = (12825128970000000000 : Int) * 1 * (981648513516133982701 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G036082F02AtanMagnitude) = N3.frac (12825128970000000000) (981648513516133982701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G036082F02AtanReduced = N3.frac (12825128970000000000) (981648513516133982701) := rfl
  have hInt14 : (981648513516133982701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (981648513516133982701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12825128970000000000 : Int) * 981648513516133982701 = (12825128970000000000 : Int) * 981648513516133982701 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G036082F02AtanMagnitude) = q11EdgeS000G036082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G036082F02AtanIndex_exact : atIdx q11EdgeS000G036082F02AtanReduced = q11EdgeS000G036082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G036082F02AtanReduced = N3.frac (12825128970000000000) (981648513516133982701) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (981648513516133982701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 981648513516133982700 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12825128970000000000 : Int) * 8 < (1 : Int) * 981648513516133982701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 879047481756133982700 rfl
  have hBridge13 : q11EdgeS000G036082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G036082F02AtanIndex]
theorem q11EdgeS000G036082F02AtanRatio_exact : (q11EdgeS000G036082F02AtanReduced - (q11EdgeS000G036082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G036082F02AtanReduced * ((q11EdgeS000G036082F02AtanIndex : Rat) / 4)) = q11EdgeS000G036082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G036082F02AtanReduced = N3.frac (12825128970000000000) (981648513516133982701) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G036082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G036082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G036082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G036082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (981648513516133982701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (981648513516133982701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12825128970000000000 : Int) * 1 - (0 : Int) * 981648513516133982701) * (981648513516133982701 : Int) = (12825128970000000000 : Int) * 981648513516133982701 * 1 := rfl
  have hBridge16 : (q11EdgeS000G036082F02AtanReduced - ((q11EdgeS000G036082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (12825128970000000000) (981648513516133982701) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (981648513516133982701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12825128970000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 981648513516133982701 * 1 := rfl
  have hBridge22 : (q11EdgeS000G036082F02AtanReduced * ((q11EdgeS000G036082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G036082F02AtanReduced * ((q11EdgeS000G036082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (981648513516133982701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (981648513516133982701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12825128970000000000 : Int) * 1 * (981648513516133982701 : Int) = (12825128970000000000 : Int) * 981648513516133982701 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082F02AtanReduced - ((q11EdgeS000G036082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082F02AtanReduced * ((q11EdgeS000G036082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12825128970000000000) (981648513516133982701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G036082F02AtanRatio = N3.frac (12825128970000000000) (981648513516133982701) := rfl
  have hInt35 : (981648513516133982701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (981648513516133982701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12825128970000000000 : Int) * 981648513516133982701 = (12825128970000000000 : Int) * 981648513516133982701 := rfl
  have hBridge38 : ((q11EdgeS000G036082F02AtanReduced - ((q11EdgeS000G036082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082F02AtanReduced * ((q11EdgeS000G036082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G036082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G036082F02AtanDown_exact : rdn q11EdgeS000G036082F02AtanRatio = q11EdgeS000G036082F02AtanDown := by
  have hBridge1 : q11EdgeS000G036082F02AtanRatio = N3.frac (12825128970000000000) (981648513516133982701) := rfl
  have hInt2 : 0 < (981648513516133982701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14364997487 : Int) * 981648513516133982701 ≤ (12825128970000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 465284075264833527613 rfl
  have hInt4 : (12825128970000000000 : Int) * 1099511627776 < ((14364997487 : Int)+1) * 981648513516133982701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 516364438251300455087 rfl
  have hBridge5 : (rdn q11EdgeS000G036082F02AtanRatio) = N3.frac (14364997487) 1099511627776 := root129_rdn_cert (14364997487 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082F02AtanDown = N3.frac (14364997487) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14364997487 : Int) * 1099511627776 = (14364997487 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G036082F02AtanRatio) = q11EdgeS000G036082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G036082F02AtanUp_exact : rup q11EdgeS000G036082F02AtanRatio = q11EdgeS000G036082F02AtanUp := by
  have hBridge1 : q11EdgeS000G036082F02AtanRatio = N3.frac (12825128970000000000) (981648513516133982701) := rfl
  have hInt2 : 0 < (981648513516133982701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14364997488 : Int)-1) * 981648513516133982701 < (12825128970000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 465284075264833527612 rfl
  have hInt4 : (12825128970000000000 : Int) * 1099511627776 ≤ (14364997488 : Int) * 981648513516133982701 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 516364438251300455088 rfl
  have hBridge5 : (rup q11EdgeS000G036082F02AtanRatio) = N3.frac (14364997488) 1099511627776 := root129_rup_cert (14364997488 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082F02AtanUp = N3.frac (897812343) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14364997488 : Int) * 68719476736 = (897812343 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G036082F02AtanRatio) = q11EdgeS000G036082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G036082F02AtanH0 : Rat := ((8946986793056405268128622498592553684384612599405686220246811147865193562892890747301432781948474348467911781055186380067813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G036082F02AtanH1 : Rat := ((2466812393327554547964011686938021907610879719943329201000402676002194985175248409168237374840209083 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G036082F02AtanH2 : Rat := ((1224275750899701370330870976764557430270352688459905580264482134867266831013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G036082F02AtanH3 : Rat := ((144669455923014371216969389913479199056831327815679 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G036082F02AtanH4 : Rat := ((13296326837385707274931415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G036082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082F02AtanP1 : Rat := ((206353152801516315169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G036082F02AtanP2 : Rat := ((42581623671125940671525528858091739498561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G036082F02AtanP3 : Rat := ((8786852295944515345328219796704242442942625166116064497971809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G036082F02AtanP4 : Rat := ((1813194674469393032800562051661769930198293551559561159420694926082272223721070721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G036082F02AtanP5 : Rat := ((374158437719678294009997750654301111115314306946772545921028465757052652521649774184934789959174066849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G036082F02AtanP6 : Rat := ((77208773270745400685412080535430698586161228051291162227113117014487458222153517166219607823983393211580036055474558732481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G036082F02AtanH6_exact : hsum (-q11EdgeS000G036082F02AtanDown ^ 2) 6 0 = q11EdgeS000G036082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G036082F02AtanDown = N3.frac (14364997487) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14364997487 : Int) * (14364997487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206353152801516315169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F02AtanDown ^ 2) = (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) := pow_two q11EdgeS000G036082F02AtanDown
  have hBridge8 : (q11EdgeS000G036082F02AtanDown ^ 2) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F02AtanDown ^ 2)) = N3.frac (-206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G036082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G036082F02AtanH5_exact : hsum (-q11EdgeS000G036082F02AtanDown ^ 2) 5 1 = q11EdgeS000G036082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G036082F02AtanDown = N3.frac (14364997487) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14364997487 : Int) * (14364997487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206353152801516315169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F02AtanDown ^ 2) = (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) := pow_two q11EdgeS000G036082F02AtanDown
  have hBridge8 : (q11EdgeS000G036082F02AtanDown ^ 2) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F02AtanDown ^ 2)) = N3.frac (-206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-206353152801516315169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F02AtanDown ^ 2)) * q11EdgeS000G036082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082F02AtanDown ^ 2)) * q11EdgeS000G036082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082F02AtanDown ^ 2)) * q11EdgeS000G036082F02AtanH6)) = q11EdgeS000G036082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F02AtanDown ^ 2) 5 0 q11EdgeS000G036082F02AtanH6 q11EdgeS000G036082F02AtanH5 q11EdgeS000G036082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_93e2ec4e68e4ee6c : q11EdgeS000G036082F02AtanH4 = N3.frac (13296326837385707274931415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G036082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F02AtanH4_exact : hsum (-q11EdgeS000G036082F02AtanDown ^ 2) 4 2 = q11EdgeS000G036082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G036082F02AtanDown = N3.frac (14364997487) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14364997487 : Int) * (14364997487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206353152801516315169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F02AtanDown ^ 2) = (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) := pow_two q11EdgeS000G036082F02AtanDown
  have hBridge8 : (q11EdgeS000G036082F02AtanDown ^ 2) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F02AtanDown ^ 2)) = N3.frac (-206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F02AtanH4 = N3.frac (13296326837385707274931415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_93e2ec4e68e4ee6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-206353152801516315169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-206353152801516315169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F02AtanDown ^ 2)) * q11EdgeS000G036082F02AtanH5) = N3.frac (-206353152801516315169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-206353152801516315169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296326837385707274931415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082F02AtanDown ^ 2)) * q11EdgeS000G036082F02AtanH5)) = N3.frac (13296326837385707274931415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296326837385707274931415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296326837385707274931415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082F02AtanDown ^ 2)) * q11EdgeS000G036082F02AtanH5)) = q11EdgeS000G036082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F02AtanDown ^ 2) 4 1 q11EdgeS000G036082F02AtanH5 q11EdgeS000G036082F02AtanH4 q11EdgeS000G036082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4c1bf5da0cbc1edc : q11EdgeS000G036082F02AtanH3 = N3.frac (144669455923014371216969389913479199056831327815679) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G036082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F02AtanH3_exact : hsum (-q11EdgeS000G036082F02AtanDown ^ 2) 3 3 = q11EdgeS000G036082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G036082F02AtanDown = N3.frac (14364997487) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14364997487 : Int) * (14364997487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206353152801516315169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F02AtanDown ^ 2) = (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) := pow_two q11EdgeS000G036082F02AtanDown
  have hBridge8 : (q11EdgeS000G036082F02AtanDown ^ 2) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F02AtanDown ^ 2)) = N3.frac (-206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F02AtanH3 = N3.frac (144669455923014371216969389913479199056831327815679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4c1bf5da0cbc1edc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F02AtanH4 = N3.frac (13296326837385707274931415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_93e2ec4e68e4ee6c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-206353152801516315169 : Int) * (13296326837385707274931415 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2743738963573955027915503633259984157999134135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F02AtanDown ^ 2)) * q11EdgeS000G036082F02AtanH4) = N3.frac (-2743738963573955027915503633259984157999134135) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2743738963573955027915503633259984157999134135 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144669455923014371216969389913479199056831327815679 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082F02AtanDown ^ 2)) * q11EdgeS000G036082F02AtanH4)) = N3.frac (144669455923014371216969389913479199056831327815679) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144669455923014371216969389913479199056831327815679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144669455923014371216969389913479199056831327815679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082F02AtanDown ^ 2)) * q11EdgeS000G036082F02AtanH4)) = q11EdgeS000G036082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F02AtanDown ^ 2) 3 2 q11EdgeS000G036082F02AtanH4 q11EdgeS000G036082F02AtanH3 q11EdgeS000G036082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7dcc1e17d9d694cc : q11EdgeS000G036082F02AtanH2 = N3.frac (1224275750899701370330870976764557430270352688459905580264482134867266831013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G036082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F02AtanH2_exact : hsum (-q11EdgeS000G036082F02AtanDown ^ 2) 2 4 = q11EdgeS000G036082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G036082F02AtanDown = N3.frac (14364997487) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14364997487 : Int) * (14364997487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206353152801516315169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F02AtanDown ^ 2) = (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) := pow_two q11EdgeS000G036082F02AtanDown
  have hBridge8 : (q11EdgeS000G036082F02AtanDown ^ 2) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F02AtanDown ^ 2)) = N3.frac (-206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F02AtanH2 = N3.frac (1224275750899701370330870976764557430270352688459905580264482134867266831013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7dcc1e17d9d694cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F02AtanH3 = N3.frac (144669455923014371216969389913479199056831327815679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4c1bf5da0cbc1edc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-206353152801516315169 : Int) * (144669455923014371216969389913479199056831327815679 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-29852998343794014070838250057020239618730414979671542758192525703734751 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F02AtanDown ^ 2)) * q11EdgeS000G036082F02AtanH3) = N3.frac (-29852998343794014070838250057020239618730414979671542758192525703734751) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-29852998343794014070838250057020239618730414979671542758192525703734751 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224275750899701370330870976764557430270352688459905580264482134867266831013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082F02AtanDown ^ 2)) * q11EdgeS000G036082F02AtanH3)) = N3.frac (1224275750899701370330870976764557430270352688459905580264482134867266831013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224275750899701370330870976764557430270352688459905580264482134867266831013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224275750899701370330870976764557430270352688459905580264482134867266831013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082F02AtanDown ^ 2)) * q11EdgeS000G036082F02AtanH3)) = q11EdgeS000G036082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F02AtanDown ^ 2) 2 3 q11EdgeS000G036082F02AtanH3 q11EdgeS000G036082F02AtanH2 q11EdgeS000G036082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_80163619522ec4ec : q11EdgeS000G036082F02AtanH1 = N3.frac (2466812393327554547964011686938021907610879719943329201000402676002194985175248409168237374840209083) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G036082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F02AtanH1_exact : hsum (-q11EdgeS000G036082F02AtanDown ^ 2) 1 5 = q11EdgeS000G036082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G036082F02AtanDown = N3.frac (14364997487) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14364997487 : Int) * (14364997487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206353152801516315169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F02AtanDown ^ 2) = (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) := pow_two q11EdgeS000G036082F02AtanDown
  have hBridge8 : (q11EdgeS000G036082F02AtanDown ^ 2) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F02AtanDown ^ 2)) = N3.frac (-206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F02AtanH1 = N3.frac (2466812393327554547964011686938021907610879719943329201000402676002194985175248409168237374840209083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_80163619522ec4ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F02AtanH2 = N3.frac (1224275750899701370330870976764557430270352688459905580264482134867266831013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7dcc1e17d9d694cc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-206353152801516315169 : Int) * (1224275750899701370330870976764557430270352688459905580264482134867266831013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-252633161096597202238383687810784755244003378604748288430381032468798101391426108283835571536197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F02AtanDown ^ 2)) * q11EdgeS000G036082F02AtanH2) = N3.frac (-252633161096597202238383687810784755244003378604748288430381032468798101391426108283835571536197) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-252633161096597202238383687810784755244003378604748288430381032468798101391426108283835571536197 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466812393327554547964011686938021907610879719943329201000402676002194985175248409168237374840209083 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082F02AtanDown ^ 2)) * q11EdgeS000G036082F02AtanH2)) = N3.frac (2466812393327554547964011686938021907610879719943329201000402676002194985175248409168237374840209083) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466812393327554547964011686938021907610879719943329201000402676002194985175248409168237374840209083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466812393327554547964011686938021907610879719943329201000402676002194985175248409168237374840209083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082F02AtanDown ^ 2)) * q11EdgeS000G036082F02AtanH2)) = q11EdgeS000G036082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F02AtanDown ^ 2) 1 4 q11EdgeS000G036082F02AtanH2 q11EdgeS000G036082F02AtanH1 q11EdgeS000G036082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b25e0d5e34067321 : q11EdgeS000G036082F02AtanH0 = N3.frac (8946986793056405268128622498592553684384612599405686220246811147865193562892890747301432781948474348467911781055186380067813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G036082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F02AtanH0_exact : hsum (-q11EdgeS000G036082F02AtanDown ^ 2) 0 6 = q11EdgeS000G036082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G036082F02AtanDown = N3.frac (14364997487) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14364997487 : Int) * (14364997487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206353152801516315169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F02AtanDown ^ 2) = (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) := pow_two q11EdgeS000G036082F02AtanDown
  have hBridge8 : (q11EdgeS000G036082F02AtanDown ^ 2) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F02AtanDown ^ 2)) = N3.frac (-206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F02AtanH0 = N3.frac (8946986793056405268128622498592553684384612599405686220246811147865193562892890747301432781948474348467911781055186380067813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b25e0d5e34067321
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F02AtanH1 = N3.frac (2466812393327554547964011686938021907610879719943329201000402676002194985175248409168237374840209083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_80163619522ec4ec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-206353152801516315169 : Int) * (2466812393327554547964011686938021907610879719943329201000402676002194985175248409168237374840209083 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-509034514732995029137432397882460167817972747573251711423522548150447395463992090288367167203237457492709830383684480027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F02AtanDown ^ 2)) * q11EdgeS000G036082F02AtanH1) = N3.frac (-509034514732995029137432397882460167817972747573251711423522548150447395463992090288367167203237457492709830383684480027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-509034514732995029137432397882460167817972747573251711423522548150447395463992090288367167203237457492709830383684480027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946986793056405268128622498592553684384612599405686220246811147865193562892890747301432781948474348467911781055186380067813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082F02AtanDown ^ 2)) * q11EdgeS000G036082F02AtanH1)) = N3.frac (8946986793056405268128622498592553684384612599405686220246811147865193562892890747301432781948474348467911781055186380067813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946986793056405268128622498592553684384612599405686220246811147865193562892890747301432781948474348467911781055186380067813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946986793056405268128622498592553684384612599405686220246811147865193562892890747301432781948474348467911781055186380067813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082F02AtanDown ^ 2)) * q11EdgeS000G036082F02AtanH1)) = q11EdgeS000G036082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F02AtanDown ^ 2) 0 5 q11EdgeS000G036082F02AtanH1 q11EdgeS000G036082F02AtanH0 q11EdgeS000G036082F02AtanH1_exact hBridge33
theorem q11EdgeS000G036082F02AtanP0_exact : (q11EdgeS000G036082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G036082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G036082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_11cd194973777136 : q11EdgeS000G036082F02AtanP1 = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G036082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F02AtanP1_exact : (q11EdgeS000G036082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G036082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G036082F02AtanP1 = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_11cd194973777136
  have hBridge2 : q11EdgeS000G036082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082F02AtanDown = N3.frac (14364997487) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14364997487 : Int) * (14364997487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206353152801516315169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F02AtanDown ^ 2) = (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) := pow_two q11EdgeS000G036082F02AtanDown
  have hBridge10 : (q11EdgeS000G036082F02AtanDown ^ 2) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (206353152801516315169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206353152801516315169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F02AtanP0 * (q11EdgeS000G036082F02AtanDown ^ 2)) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (206353152801516315169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (206353152801516315169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F02AtanP0 * (q11EdgeS000G036082F02AtanDown ^ 2)) = q11EdgeS000G036082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F02AtanDown ^ 2) 0 q11EdgeS000G036082F02AtanP0 q11EdgeS000G036082F02AtanP1 q11EdgeS000G036082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3f4adac85a81d920 : q11EdgeS000G036082F02AtanP2 = N3.frac (42581623671125940671525528858091739498561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G036082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F02AtanP2_exact : (q11EdgeS000G036082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G036082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G036082F02AtanP2 = N3.frac (42581623671125940671525528858091739498561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3f4adac85a81d920
  have hBridge2 : q11EdgeS000G036082F02AtanP1 = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_11cd194973777136
  have hBridge3 : q11EdgeS000G036082F02AtanDown = N3.frac (14364997487) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14364997487 : Int) * (14364997487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206353152801516315169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F02AtanDown ^ 2) = (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) := pow_two q11EdgeS000G036082F02AtanDown
  have hBridge10 : (q11EdgeS000G036082F02AtanDown ^ 2) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (206353152801516315169 : Int) * (206353152801516315169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (42581623671125940671525528858091739498561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F02AtanP1 * (q11EdgeS000G036082F02AtanDown ^ 2)) = N3.frac (42581623671125940671525528858091739498561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42581623671125940671525528858091739498561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (42581623671125940671525528858091739498561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F02AtanP1 * (q11EdgeS000G036082F02AtanDown ^ 2)) = q11EdgeS000G036082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F02AtanDown ^ 2) 1 q11EdgeS000G036082F02AtanP1 q11EdgeS000G036082F02AtanP2 q11EdgeS000G036082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8f30ff445f1892cf : q11EdgeS000G036082F02AtanP3 = N3.frac (8786852295944515345328219796704242442942625166116064497971809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G036082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F02AtanP3_exact : (q11EdgeS000G036082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G036082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G036082F02AtanP3 = N3.frac (8786852295944515345328219796704242442942625166116064497971809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8f30ff445f1892cf
  have hBridge2 : q11EdgeS000G036082F02AtanP2 = N3.frac (42581623671125940671525528858091739498561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3f4adac85a81d920
  have hBridge3 : q11EdgeS000G036082F02AtanDown = N3.frac (14364997487) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14364997487 : Int) * (14364997487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206353152801516315169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F02AtanDown ^ 2) = (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) := pow_two q11EdgeS000G036082F02AtanDown
  have hBridge10 : (q11EdgeS000G036082F02AtanDown ^ 2) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42581623671125940671525528858091739498561 : Int) * (206353152801516315169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8786852295944515345328219796704242442942625166116064497971809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F02AtanP2 * (q11EdgeS000G036082F02AtanDown ^ 2)) = N3.frac (8786852295944515345328219796704242442942625166116064497971809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8786852295944515345328219796704242442942625166116064497971809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8786852295944515345328219796704242442942625166116064497971809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F02AtanP2 * (q11EdgeS000G036082F02AtanDown ^ 2)) = q11EdgeS000G036082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F02AtanDown ^ 2) 2 q11EdgeS000G036082F02AtanP2 q11EdgeS000G036082F02AtanP3 q11EdgeS000G036082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a8214aa24155de78 : q11EdgeS000G036082F02AtanP4 = N3.frac (1813194674469393032800562051661769930198293551559561159420694926082272223721070721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G036082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F02AtanP4_exact : (q11EdgeS000G036082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G036082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G036082F02AtanP4 = N3.frac (1813194674469393032800562051661769930198293551559561159420694926082272223721070721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a8214aa24155de78
  have hBridge2 : q11EdgeS000G036082F02AtanP3 = N3.frac (8786852295944515345328219796704242442942625166116064497971809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8f30ff445f1892cf
  have hBridge3 : q11EdgeS000G036082F02AtanDown = N3.frac (14364997487) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14364997487 : Int) * (14364997487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206353152801516315169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F02AtanDown ^ 2) = (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) := pow_two q11EdgeS000G036082F02AtanDown
  have hBridge10 : (q11EdgeS000G036082F02AtanDown ^ 2) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8786852295944515345328219796704242442942625166116064497971809 : Int) * (206353152801516315169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1813194674469393032800562051661769930198293551559561159420694926082272223721070721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F02AtanP3 * (q11EdgeS000G036082F02AtanDown ^ 2)) = N3.frac (1813194674469393032800562051661769930198293551559561159420694926082272223721070721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1813194674469393032800562051661769930198293551559561159420694926082272223721070721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1813194674469393032800562051661769930198293551559561159420694926082272223721070721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F02AtanP3 * (q11EdgeS000G036082F02AtanDown ^ 2)) = q11EdgeS000G036082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F02AtanDown ^ 2) 3 q11EdgeS000G036082F02AtanP3 q11EdgeS000G036082F02AtanP4 q11EdgeS000G036082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_effb7a857588f158 : q11EdgeS000G036082F02AtanP5 = N3.frac (374158437719678294009997750654301111115314306946772545921028465757052652521649774184934789959174066849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G036082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F02AtanP5_exact : (q11EdgeS000G036082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G036082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G036082F02AtanP5 = N3.frac (374158437719678294009997750654301111115314306946772545921028465757052652521649774184934789959174066849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_effb7a857588f158
  have hBridge2 : q11EdgeS000G036082F02AtanP4 = N3.frac (1813194674469393032800562051661769930198293551559561159420694926082272223721070721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a8214aa24155de78
  have hBridge3 : q11EdgeS000G036082F02AtanDown = N3.frac (14364997487) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14364997487 : Int) * (14364997487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206353152801516315169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F02AtanDown ^ 2) = (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) := pow_two q11EdgeS000G036082F02AtanDown
  have hBridge10 : (q11EdgeS000G036082F02AtanDown ^ 2) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1813194674469393032800562051661769930198293551559561159420694926082272223721070721 : Int) * (206353152801516315169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (374158437719678294009997750654301111115314306946772545921028465757052652521649774184934789959174066849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F02AtanP4 * (q11EdgeS000G036082F02AtanDown ^ 2)) = N3.frac (374158437719678294009997750654301111115314306946772545921028465757052652521649774184934789959174066849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (374158437719678294009997750654301111115314306946772545921028465757052652521649774184934789959174066849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (374158437719678294009997750654301111115314306946772545921028465757052652521649774184934789959174066849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F02AtanP4 * (q11EdgeS000G036082F02AtanDown ^ 2)) = q11EdgeS000G036082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F02AtanDown ^ 2) 4 q11EdgeS000G036082F02AtanP4 q11EdgeS000G036082F02AtanP5 q11EdgeS000G036082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_16a4c6b25e6201b8 : q11EdgeS000G036082F02AtanP6 = N3.frac (77208773270745400685412080535430698586161228051291162227113117014487458222153517166219607823983393211580036055474558732481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G036082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F02AtanP6_exact : (q11EdgeS000G036082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G036082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G036082F02AtanP6 = N3.frac (77208773270745400685412080535430698586161228051291162227113117014487458222153517166219607823983393211580036055474558732481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_16a4c6b25e6201b8
  have hBridge2 : q11EdgeS000G036082F02AtanP5 = N3.frac (374158437719678294009997750654301111115314306946772545921028465757052652521649774184934789959174066849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_effb7a857588f158
  have hBridge3 : q11EdgeS000G036082F02AtanDown = N3.frac (14364997487) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14364997487 : Int) * (14364997487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (206353152801516315169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F02AtanDown ^ 2) = (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanDown) := pow_two q11EdgeS000G036082F02AtanDown
  have hBridge10 : (q11EdgeS000G036082F02AtanDown ^ 2) = N3.frac (206353152801516315169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (374158437719678294009997750654301111115314306946772545921028465757052652521649774184934789959174066849 : Int) * (206353152801516315169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (77208773270745400685412080535430698586161228051291162227113117014487458222153517166219607823983393211580036055474558732481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F02AtanP5 * (q11EdgeS000G036082F02AtanDown ^ 2)) = N3.frac (77208773270745400685412080535430698586161228051291162227113117014487458222153517166219607823983393211580036055474558732481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77208773270745400685412080535430698586161228051291162227113117014487458222153517166219607823983393211580036055474558732481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (77208773270745400685412080535430698586161228051291162227113117014487458222153517166219607823983393211580036055474558732481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F02AtanP5 * (q11EdgeS000G036082F02AtanDown ^ 2)) = q11EdgeS000G036082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F02AtanDown ^ 2) 5 q11EdgeS000G036082F02AtanP5 q11EdgeS000G036082F02AtanP6 q11EdgeS000G036082F02AtanP5_exact hBridge19
def q11EdgeS000G036082F02AtanSeries : QI := ⟨((2019879009522962401443380122195000597391573601180226090746336148727748262344640935673369680984924185705872612677399669589312327364004543135869968423900025597273 : Rat) / (45045 * 2 ^ 520)), ((2019879009663581564892371678347154324278035414298289838844625368541421947656931615328002825838753457090007027743565907515260060267265244492044985983170874036903 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G036082F02AtanShifted : QI := ⟨((2019879009522962401443380122195000597391573601180226090746336148727748262344640935673369680984924185705872612677399669589312327364004543135869968423900025597273 : Rat) / (45045 * 2 ^ 520)), ((2019879009663581564892371678347154324278035414298289838844625368541421947656931615328002825838753457090007027743565907515260060267265244492044985983170874036903 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G036082F02AtanPositive : QI := ⟨((4593748461016814398260898281879019283284269981550532310195784893821511079845559035978874455953880640747736537308343546976618672142634871907118748895250521901418408049212405557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4593748461019496495967159985039374126679786589156554518252769671320730243086520581845882000024967482589506445500027398008843871151001148447529370870822896988984278196172343499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G036082F02AtanValue : QI := ⟨((1712744645933 : Rat) / 1099511627776), ((1712744645935 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_464cce5847ac6dd8 : q11EdgeS000G036082F02AtanSeries.lo = N3.frac (2019879009522962401443380122195000597391573601180226090746336148727748262344640935673369680984924185705872612677399669589312327364004543135869968423900025597273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e48e5fe177574a97 : q11EdgeS000G036082F02AtanSeries.hi = N3.frac (2019879009663581564892371678347154324278035414298289838844625368541421947656931615328002825838753457090007027743565907515260060267265244492044985983170874036903) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F02AtanSeries_exact : atser q11EdgeS000G036082F02AtanRatio = q11EdgeS000G036082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G036082F02AtanRatio q11EdgeS000G036082F02AtanDown q11EdgeS000G036082F02AtanUp q11EdgeS000G036082F02AtanH0 q11EdgeS000G036082F02AtanP6 q11EdgeS000G036082F02AtanSeries
    q11EdgeS000G036082F02AtanDown_exact q11EdgeS000G036082F02AtanUp_exact q11EdgeS000G036082F02AtanH0_exact q11EdgeS000G036082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F02AtanDown = N3.frac (14364997487) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G036082F02AtanUp = N3.frac (897812343) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G036082F02AtanH0 = N3.frac (8946986793056405268128622498592553684384612599405686220246811147865193562892890747301432781948474348467911781055186380067813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b25e0d5e34067321
  have hBridge7 : q11EdgeS000G036082F02AtanP6 = N3.frac (77208773270745400685412080535430698586161228051291162227113117014487458222153517166219607823983393211580036055474558732481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_16a4c6b25e6201b8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (14364997487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14364997487 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G036082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14364997487 : Int) * (8946986793056405268128622498592553684384612599405686220246811147865193562892890747301432781948474348467911781055186380067813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (128523442798477450725921223385053694713097551131931220247355970658847090945724952035150633944189252979225515034995446557990760634585931 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanH0) = N3.frac (128523442798477450725921223385053694713097551131931220247355970658847090945724952035150633944189252979225515034995446557990760634585931) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14364997487 : Int) * (77208773270745400685412080535430698586161228051291162227113117014487458222153517166219607823983393211580036055474558732481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1109103834008610451462752614450903599652860493933631452497789249177849279954252761820956027681646981814080077236261428784523470275247 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanP6) = N3.frac (1109103834008610451462752614450903599652860493933631452497789249177849279954252761820956027681646981814080077236261428784523470275247) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1109103834008610451462752614450903599652860493933631452497789249177849279954252761820956027681646981814080077236261428784523470275247 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1109103834008610451462752614450903599652860493933631452497789249177849279954252761820956027681646981814080077236261428784523470275247 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanP6) / (13 : Rat)) = N3.frac (1109103834008610451462752614450903599652860493933631452497789249177849279954252761820956027681646981814080077236261428784523470275247) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((128523442798477450725921223385053694713097551131931220247355970658847090945724952035150633944189252979225515034995446557990760634585931 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1109103834008610451462752614450903599652860493933631452497789249177849279954252761820956027681646981814080077236261428784523470275247 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2019879009522962401443380122195000597391573601180226090746336148727748262344640935673369680984924185705872612677399669589312327364004543135869968423900025597273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanH0) - ((q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanP6) / (13 : Rat))) = N3.frac (2019879009522962401443380122195000597391573601180226090746336148727748262344640935673369680984924185705872612677399669589312327364004543135869968423900025597273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((128523442798477450725921223385053694713097551131931220247355970658847090945724952035150633944189252979225515034995446557990760634585931 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1109103834008610451462752614450903599652860493933631452497789249177849279954252761820956027681646981814080077236261428784523470275247 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2019879009522962401443387808284570277062002238055844235508281743050971222410606745352866483480434268677512031902671503402896298938939790427571445171549033058983 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanH0) + ((q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanP6) / (13 : Rat))) = N3.frac (2019879009522962401443387808284570277062002238055844235508281743050971222410606745352866483480434268677512031902671503402896298938939790427571445171549033058983) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((897812343 : Int) * 1099511627776 - (14364997487 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G036082F02AtanUp - q11EdgeS000G036082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2019879009522962401443387808284570277062002238055844235508281743050971222410606745352866483480434268677512031902671503402896298938939790427571445171549033058983 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2019879009663581564892371678347154324278035414298289838844625368541421947656931615328002825838753457090007027743565907515260060267265244492044985983170874036903 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanH0) + ((q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G036082F02AtanUp - q11EdgeS000G036082F02AtanDown)) = N3.frac (2019879009663581564892371678347154324278035414298289838844625368541421947656931615328002825838753457090007027743565907515260060267265244492044985983170874036903) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G036082F02AtanSeries.lo = N3.frac (2019879009522962401443380122195000597391573601180226090746336148727748262344640935673369680984924185705872612677399669589312327364004543135869968423900025597273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_464cce5847ac6dd8
  have hBridge52 : q11EdgeS000G036082F02AtanSeries.hi = N3.frac (2019879009663581564892371678347154324278035414298289838844625368541421947656931615328002825838753457090007027743565907515260060267265244492044985983170874036903) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e48e5fe177574a97
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2019879009522962401443380122195000597391573601180226090746336148727748262344640935673369680984924185705872612677399669589312327364004543135869968423900025597273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2019879009522962401443380122195000597391573601180226090746336148727748262344640935673369680984924185705872612677399669589312327364004543135869968423900025597273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanH0) - ((q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanP6) / (13 : Rat))) = q11EdgeS000G036082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2019879009663581564892371678347154324278035414298289838844625368541421947656931615328002825838753457090007027743565907515260060267265244492044985983170874036903 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2019879009663581564892371678347154324278035414298289838844625368541421947656931615328002825838753457090007027743565907515260060267265244492044985983170874036903 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanH0) + ((q11EdgeS000G036082F02AtanDown * q11EdgeS000G036082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G036082F02AtanUp - q11EdgeS000G036082F02AtanDown)) = q11EdgeS000G036082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f08cce5a4b8d64f5 : q11EdgeS000G036082F02AtanShifted.lo = N3.frac (2019879009522962401443380122195000597391573601180226090746336148727748262344640935673369680984924185705872612677399669589312327364004543135869968423900025597273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_66e8520186b5adf7 : q11EdgeS000G036082F02AtanShifted.hi = N3.frac (2019879009663581564892371678347154324278035414298289838844625368541421947656931615328002825838753457090007027743565907515260060267265244492044985983170874036903) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F02AtanShifted_exact : atanS q11EdgeS000G036082F02AtanReduced = q11EdgeS000G036082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G036082F02AtanReduced q11EdgeS000G036082F02AtanRatio q11EdgeS000G036082F02AtanIndex q11EdgeS000G036082F02AtanSeries q11EdgeS000G036082F02AtanShifted
    q11EdgeS000G036082F02AtanIndex_exact q11EdgeS000G036082F02AtanRatio_exact q11EdgeS000G036082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F02AtanSeries.lo = N3.frac (2019879009522962401443380122195000597391573601180226090746336148727748262344640935673369680984924185705872612677399669589312327364004543135869968423900025597273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_464cce5847ac6dd8
  have hBridge5 : q11EdgeS000G036082F02AtanSeries.hi = N3.frac (2019879009663581564892371678347154324278035414298289838844625368541421947656931615328002825838753457090007027743565907515260060267265244492044985983170874036903) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e48e5fe177574a97
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2019879009522962401443380122195000597391573601180226090746336148727748262344640935673369680984924185705872612677399669589312327364004543135869968423900025597273 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2019879009522962401443380122195000597391573601180226090746336148727748262344640935673369680984924185705872612677399669589312327364004543135869968423900025597273 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G036082F02AtanSeries.lo) = N3.frac (2019879009522962401443380122195000597391573601180226090746336148727748262344640935673369680984924185705872612677399669589312327364004543135869968423900025597273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2019879009663581564892371678347154324278035414298289838844625368541421947656931615328002825838753457090007027743565907515260060267265244492044985983170874036903 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2019879009663581564892371678347154324278035414298289838844625368541421947656931615328002825838753457090007027743565907515260060267265244492044985983170874036903 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G036082F02AtanSeries.hi) = N3.frac (2019879009663581564892371678347154324278035414298289838844625368541421947656931615328002825838753457090007027743565907515260060267265244492044985983170874036903) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G036082F02AtanShifted.lo = N3.frac (2019879009522962401443380122195000597391573601180226090746336148727748262344640935673369680984924185705872612677399669589312327364004543135869968423900025597273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f08cce5a4b8d64f5
  have hBridge17 : q11EdgeS000G036082F02AtanShifted.hi = N3.frac (2019879009663581564892371678347154324278035414298289838844625368541421947656931615328002825838753457090007027743565907515260060267265244492044985983170874036903) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66e8520186b5adf7
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2019879009522962401443380122195000597391573601180226090746336148727748262344640935673369680984924185705872612677399669589312327364004543135869968423900025597273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2019879009522962401443380122195000597391573601180226090746336148727748262344640935673369680984924185705872612677399669589312327364004543135869968423900025597273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G036082F02AtanSeries.lo) = q11EdgeS000G036082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2019879009663581564892371678347154324278035414298289838844625368541421947656931615328002825838753457090007027743565907515260060267265244492044985983170874036903 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2019879009663581564892371678347154324278035414298289838844625368541421947656931615328002825838753457090007027743565907515260060267265244492044985983170874036903 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G036082F02AtanSeries.hi) = q11EdgeS000G036082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G036082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_002cc889531e75e5 : q11EdgeS000G036082F02AtanPositive.lo = N3.frac (4593748461016814398260898281879019283284269981550532310195784893821511079845559035978874455953880640747736537308343546976618672142634871907118748895250521901418408049212405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c5fa42af4e56ca11 : q11EdgeS000G036082F02AtanPositive.hi = N3.frac (4593748461019496495967159985039374126679786589156554518252769671320730243086520581845882000024967482589506445500027398008843871151001148447529370870822896988984278196172343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F02AtanPositive_exact : atanP q11EdgeS000G036082F02AtanMagnitude = q11EdgeS000G036082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G036082F02AtanMagnitude q11EdgeS000G036082F02AtanReduced q11EdgeS000G036082F02AtanShifted q11EdgeS000G036082F02AtanPositive
    q11EdgeS000G036082F02AtanReduced_exact q11EdgeS000G036082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F02AtanMagnitude = N3.frac (981648513516133982701) (12825128970000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt7 : (1 : Int) * 12825128970000000000 < (981648513516133982701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 968823384546133982700 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G036082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G036082F02AtanShifted.lo = N3.frac (2019879009522962401443380122195000597391573601180226090746336148727748262344640935673369680984924185705872612677399669589312327364004543135869968423900025597273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f08cce5a4b8d64f5
  have hBridge24 : q11EdgeS000G036082F02AtanShifted.hi = N3.frac (2019879009663581564892371678347154324278035414298289838844625368541421947656931615328002825838753457090007027743565907515260060267265244492044985983170874036903) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66e8520186b5adf7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2019879009663581564892371678347154324278035414298289838844625368541421947656931615328002825838753457090007027743565907515260060267265244492044985983170874036903 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4593748461016814398260898281879019283284269981550532310195784893821511079845559035978874455953880640747736537308343546976618672142634871907118748895250521901418408049212405557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082F02AtanShifted.hi) = N3.frac (4593748461016814398260898281879019283284269981550532310195784893821511079845559035978874455953880640747736537308343546976618672142634871907118748895250521901418408049212405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2019879009522962401443380122195000597391573601180226090746336148727748262344640935673369680984924185705872612677399669589312327364004543135869968423900025597273 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4593748461019496495967159985039374126679786589156554518252769671320730243086520581845882000024967482589506445500027398008843871151001148447529370870822896988984278196172343499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082F02AtanShifted.lo) = N3.frac (4593748461019496495967159985039374126679786589156554518252769671320730243086520581845882000024967482589506445500027398008843871151001148447529370870822896988984278196172343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G036082F02AtanPositive.lo = N3.frac (4593748461016814398260898281879019283284269981550532310195784893821511079845559035978874455953880640747736537308343546976618672142634871907118748895250521901418408049212405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_002cc889531e75e5
  have hBridge46 : q11EdgeS000G036082F02AtanPositive.hi = N3.frac (4593748461019496495967159985039374126679786589156554518252769671320730243086520581845882000024967482589506445500027398008843871151001148447529370870822896988984278196172343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5fa42af4e56ca11
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4593748461016814398260898281879019283284269981550532310195784893821511079845559035978874455953880640747736537308343546976618672142634871907118748895250521901418408049212405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4593748461016814398260898281879019283284269981550532310195784893821511079845559035978874455953880640747736537308343546976618672142634871907118748895250521901418408049212405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082F02AtanShifted.hi) = q11EdgeS000G036082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4593748461019496495967159985039374126679786589156554518252769671320730243086520581845882000024967482589506445500027398008843871151001148447529370870822896988984278196172343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4593748461019496495967159985039374126679786589156554518252769671320730243086520581845882000024967482589506445500027398008843871151001148447529370870822896988984278196172343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082F02AtanShifted.lo) = q11EdgeS000G036082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G036082F02AtanValue_exact : atanI q11EdgeS000G036082F02AtanArgument = q11EdgeS000G036082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G036082F02AtanArgument q11EdgeS000G036082F02AtanMagnitude q11EdgeS000G036082F02AtanPositive q11EdgeS000G036082F02AtanValue
    q11EdgeS000G036082F02AtanMagnitude_exact q11EdgeS000G036082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F02AtanArgument = N3.frac (981648513516133982701) (12825128970000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt7 : (0 : Int) * 12825128970000000000 ≤ (981648513516133982701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 981648513516133982701 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G036082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082F02AtanPositive.lo = N3.frac (4593748461016814398260898281879019283284269981550532310195784893821511079845559035978874455953880640747736537308343546976618672142634871907118748895250521901418408049212405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_002cc889531e75e5
  have hBridge10 : q11EdgeS000G036082F02AtanPositive.hi = N3.frac (4593748461019496495967159985039374126679786589156554518252769671320730243086520581845882000024967482589506445500027398008843871151001148447529370870822896988984278196172343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5fa42af4e56ca11
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1712744645933 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4593748461016814398260898281879019283284269981550532310195784893821511079845559035978874455953880640747736537308343546976618672142634871907118748895250521901418408049212405557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2806515437611596453507590160236187618338344184403694066639547252336248847160196501469330574943151063253754561059303248805699482725845247975011214755898210240112748749737951232 rfl
  have hInt13 : (4593748461016814398260898281879019283284269981550532310195784893821511079845559035978874455953880640747736537308343546976618672142634871907118748895250521901418408049212405557 : Int) * 1099511627776 < ((1712744645933 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 142482161042037757187292437635796457893628634876503002205949941181558090020774805025007451233255991923479252671215619166504343696342902626732455749370628159887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G036082F02AtanPositive.lo) = N3.frac (1712744645933) 1099511627776 := root129_rdn_cert (1712744645933 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1712744645935 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4593748461019496495967159985039374126679786589156554518252769671320730243086520581845882000024967482589506445500027398008843871151001148447529370870822896988984278196172343499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2806515453824043392504584973934231751445311846264571872413690802860734925633975190647743879666241592768908422143010773927841417674701909175446586078609794745878453218101428223 rfl
  have hInt17 : (4593748461019496495967159985039374126679786589156554518252769671320730243086520581845882000024967482589506445500027398008843871151001148447529370870822896988984278196172343499 : Int) * 1099511627776 ≤ (1712744645935 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 142482144829590818190297623937752324786660973015625196431806390657072011546996115846594146510165462408325391587508094044362408747486241426297084426659043654121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G036082F02AtanPositive.hi) = N3.frac (1712744645935) 1099511627776 := root129_rup_cert (1712744645935 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G036082F02AtanValue.lo = N3.frac (1712744645933) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G036082F02AtanValue.hi = N3.frac (1712744645935) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712744645933 : Int) * 1099511627776 = (1712744645933 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G036082F02AtanPositive.lo) = q11EdgeS000G036082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712744645935 : Int) * 1099511627776 = (1712744645935 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G036082F02AtanPositive.hi) = q11EdgeS000G036082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G036082F02 : EV := ⟨⟨((3292457819593 : Rat) / 1099511627776), ((1646228909851 : Rat) / 549755813888)⟩, ⟨((3496925167405 : Rat) / 2199023255552), ((3496925167449 : Rat) / 2199023255552)⟩, ⟨((1712744645933 : Rat) / 1099511627776), ((1712744645935 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G036082F02AtU_exact : edge q11EdgeS000G036082F02U q11EdgeS000G036082Y = q11EdgeS000G036082F02 := by
  refine q11Edge082_exact q11EdgeS000G036082F02U q11EdgeS000G036082Y q11EdgeS000G036082F02LogArgument q11EdgeS000G036082F02AtanArgument q11EdgeS000G036082F02LogValue q11EdgeS000G036082F02AtanValue q11EdgeS000G036082F02
    q11EdgeS000G036082F02LogArgument_exact q11EdgeS000G036082F02AtanArgument_exact q11EdgeS000G036082F02LogValue_exact q11EdgeS000G036082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F02U = N3.frac (981648513516133982701) (200156827609215245000) := rfl
  have hBridge5 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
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
  have hInt17 : 0 < (200156827609215245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200156827609215244999 rfl
  have hInt18 : (0 : Int) * 200156827609215245000 ≤ (981648513516133982701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 981648513516133982701 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G036082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40031365521843049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40031365521843048 rfl
  have hInt22 : (0 : Int) * 40031365521843049 ≤ (2565025794000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2565025794000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G036082F02LogValue.lo = N3.frac (3496925167405) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G036082F02LogValue.hi = N3.frac (3496925167449) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3496925167405 : Int) * (2199023255552 : Int) = (3496925167405 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F02LogValue.lo) = N3.frac (3496925167405) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3496925167449 : Int) * (2199023255552 : Int) = (3496925167449 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F02LogValue.hi) = N3.frac (3496925167449) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G036082F02AtanValue.lo = N3.frac (1712744645933) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G036082F02AtanValue.hi = N3.frac (1712744645935) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3496925167405 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297901911853 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F02LogValue.lo) - (1 : Rat)) = N3.frac (1297901911853) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (981648513516133982701 : Int) * (1297901911853 : Int) * (440149518670176944895809290240000 : Int) = (1274083482460245807508931128854953 : Int) * 200156827609215245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F02LogValue.lo) - (1 : Rat))) = N3.frac (1274083482460245807508931128854953) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2565025794000000 : Int) * (1712744645933 : Int) * (343866811461075738199851008 : Int) = (34322142151199548404703125 : Int) * 40031365521843049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G036082Y * q11EdgeS000G036082F02AtanValue.lo) = N3.frac (34322142151199548404703125) (343866811461075738199851008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1274083482460245807508931128854953 : Int) * 343866811461075738199851008 + (34322142151199548404703125 : Int) * 440149518670176944895809290240000) * (440149518670176944895809290240000 : Int) = (1318015824413781229466951128854953 : Int) * 440149518670176944895809290240000 * 343866811461075738199851008 := rfl
  have hBridge57 : ((q11EdgeS000G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F02AtanValue.lo)) = N3.frac (1318015824413781229466951128854953) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3496925167449 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297901911897 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F02LogValue.hi) - (1 : Rat)) = N3.frac (1297901911897) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (981648513516133982701 : Int) * (1297901911897 : Int) * (440149518670176944895809290240000 : Int) = (1274083482503438342103641024093797 : Int) * 200156827609215245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F02LogValue.hi) - (1 : Rat))) = N3.frac (1274083482503438342103641024093797) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2565025794000000 : Int) * (1712744645935 : Int) * (343866811461075738199851008 : Int) = (34322142151239626932734375 : Int) * 40031365521843049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G036082Y * q11EdgeS000G036082F02AtanValue.hi) = N3.frac (34322142151239626932734375) (343866811461075738199851008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1274083482503438342103641024093797 : Int) * 343866811461075738199851008 + (34322142151239626932734375 : Int) * 440149518670176944895809290240000) * (440149518670176944895809290240000 : Int) = (1318015824457025064577541024093797 : Int) * 440149518670176944895809290240000 * 343866811461075738199851008 := rfl
  have hBridge77 : ((q11EdgeS000G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F02AtanValue.hi)) = N3.frac (1318015824457025064577541024093797) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (440149518670176944895809290240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3292457819593 : Int) * 440149518670176944895809290240000 ≤ (1318015824413781229466951128854953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3971671207646176406800357654528 rfl
  have hInt80 : (1318015824413781229466951128854953 : Int) * 1099511627776 < ((3292457819593 : Int)+1) * 440149518670176944895809290240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 436177847462530768489008932585471 rfl
  have hBridge81 : (rdn ((q11EdgeS000G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F02AtanValue.lo))) = N3.frac (3292457819593) 1099511627776 := root129_rdn_cert (3292457819593 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (440149518670176944895809290240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3292457819702 : Int)-1) * 440149518670176944895809290240000 < (1318015824457025064577541024093797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14923188550172817298075756265471 rfl
  have hInt84 : (1318015824457025064577541024093797 : Int) * 1099511627776 ≤ (3292457819702 : Int) * 440149518670176944895809290240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 425226330120004127597733533974528 rfl
  have hBridge85 : (rup ((q11EdgeS000G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F02AtanValue.hi))) = N3.frac (3292457819702) 1099511627776 := root129_rup_cert (3292457819702 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G036082F02.g.lo = N3.frac (3292457819593) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3292457819593 : Int) * 1099511627776 = (3292457819593 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F02AtanValue.lo))) = q11EdgeS000G036082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G036082F02.g.hi = N3.frac (1646228909851) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3292457819702 : Int) * 549755813888 = (1646228909851 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F02AtanValue.hi))) = q11EdgeS000G036082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G036082F02.l.lo = N3.frac (3496925167405) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3496925167405 : Int) * 2199023255552 = (3496925167405 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F02LogValue.lo) = q11EdgeS000G036082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G036082F02.l.hi = N3.frac (3496925167449) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3496925167449 : Int) * 2199023255552 = (3496925167449 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F02LogValue.hi) = q11EdgeS000G036082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G036082F02.a.lo = N3.frac (1712744645933) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1712744645933 : Int) * 1099511627776 = (1712744645933 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G036082F02AtanValue.lo = q11EdgeS000G036082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G036082F02.a.hi = N3.frac (1712744645935) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1712744645935 : Int) * 1099511627776 = (1712744645935 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G036082F02AtanValue.hi = q11EdgeS000G036082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G036082F02_exact : edge (q11EdgeS000G036082X + frequencyEdge 2) q11EdgeS000G036082Y = q11EdgeS000G036082F02 := by
  rw [q11EdgeS000G036082F02U_exact]
  exact q11EdgeS000G036082F02AtU_exact

end Li2Lean.P0.Q11Data
end
