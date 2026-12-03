/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G028.Coordinates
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
def q11EdgeS002G028082P05U : Rat := ((59541689933925530053 : Rat) / 39334273864684422500)
def q11EdgeS002G028082P05LogArgument : Rat := ((3600885079398337386378420343777006182809 : Rat) / 1547185100461996014603835514158506250000)
def q11EdgeS002G028082P05AtanArgument : Rat := ((59541689933925530053 : Rat) / 7461383196875000000)
theorem q11EdgeS002G028082P05U_exact : q11EdgeS002G028082X - pinnedEdge 5 = q11EdgeS002G028082P05U := by
  have hBridge1 : q11EdgeS002G028082X = N3.frac (187918359131048799481) (78668547729368845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39334273864684422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187918359131048799481 : Int) * 32 - (28 : Int) * 78668547729368845000) * (39334273864684422500 : Int) = (59541689933925530053 : Int) * 78668547729368845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G028082X - pinnedEdge 5) = N3.frac (59541689933925530053) (39334273864684422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G028082P05U = N3.frac (59541689933925530053) (39334273864684422500) := rfl
  have hInt9 : (39334273864684422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39334273864684422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (59541689933925530053 : Int) * 39334273864684422500 = (59541689933925530053 : Int) * 39334273864684422500 := rfl
  have hBridge12 : (q11EdgeS002G028082X - pinnedEdge 5) = q11EdgeS002G028082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G028082P05LogArgument_exact : q11EdgeS002G028082P05U ^ 2 + q11EdgeS002G028082Y ^ 2 = q11EdgeS002G028082P05LogArgument := by
  have hBridge1 : q11EdgeS002G028082P05U = N3.frac (59541689933925530053) (39334273864684422500) := rfl
  have hInt2 : (39334273864684422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39334273864684422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1547185100461996014603835514158506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59541689933925530053 : Int) * (59541689933925530053 : Int) * (1547185100461996014603835514158506250000 : Int) = (3545212840187728791368654718777006182809 : Int) * 39334273864684422500 * 39334273864684422500 := rfl
  have hBridge6 : (q11EdgeS002G028082P05U * q11EdgeS002G028082P05U) = N3.frac (3545212840187728791368654718777006182809) (1547185100461996014603835514158506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P05U ^ 2) = (q11EdgeS002G028082P05U * q11EdgeS002G028082P05U) := pow_two q11EdgeS002G028082P05U
  have hBridge8 : (q11EdgeS002G028082P05U ^ 2) = N3.frac (3545212840187728791368654718777006182809) (1547185100461996014603835514158506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt10 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247549616073919362336613682265361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2984553278750000 : Int) * (2984553278750000 : Int) * (247549616073919362336613682265361 : Int) = (8907558273697375201562500000000 : Int) * 15733709545873769 * 15733709545873769 := rfl
  have hBridge14 : (q11EdgeS002G028082Y * q11EdgeS002G028082Y) = N3.frac (8907558273697375201562500000000) (247549616073919362336613682265361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G028082Y ^ 2) = (q11EdgeS002G028082Y * q11EdgeS002G028082Y) := pow_two q11EdgeS002G028082Y
  have hBridge16 : (q11EdgeS002G028082Y ^ 2) = N3.frac (8907558273697375201562500000000) (247549616073919362336613682265361) := hBridge15.trans hBridge14
  have hInt17 : (1547185100461996014603835514158506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (247549616073919362336613682265361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1547185100461996014603835514158506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3545212840187728791368654718777006182809 : Int) * 247549616073919362336613682265361 + (8907558273697375201562500000000 : Int) * 1547185100461996014603835514158506250000) * (1547185100461996014603835514158506250000 : Int) = (3600885079398337386378420343777006182809 : Int) * 1547185100461996014603835514158506250000 * 247549616073919362336613682265361 := rfl
  have hBridge21 : ((q11EdgeS002G028082P05U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = N3.frac (3600885079398337386378420343777006182809) (1547185100461996014603835514158506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G028082P05LogArgument = N3.frac (3600885079398337386378420343777006182809) (1547185100461996014603835514158506250000) := rfl
  have hInt23 : (1547185100461996014603835514158506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1547185100461996014603835514158506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3600885079398337386378420343777006182809 : Int) * 1547185100461996014603835514158506250000 = (3600885079398337386378420343777006182809 : Int) * 1547185100461996014603835514158506250000 := rfl
  have hBridge26 : ((q11EdgeS002G028082P05U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = q11EdgeS002G028082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G028082P05AtanArgument_exact : q11EdgeS002G028082P05U / q11EdgeS002G028082Y = q11EdgeS002G028082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G028082P05U = N3.frac (59541689933925530053) (39334273864684422500) := rfl
  have hBridge2 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt3 : (39334273864684422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7461383196875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2984553278750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59541689933925530053 : Int) * 15733709545873769 * (7461383196875000000 : Int) = (59541689933925530053 : Int) * 39334273864684422500 * (2984553278750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G028082P05U / q11EdgeS002G028082Y) = N3.frac (59541689933925530053) (7461383196875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G028082P05AtanArgument = N3.frac (59541689933925530053) (7461383196875000000) := rfl
  have hInt10 : (7461383196875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7461383196875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59541689933925530053 : Int) * 7461383196875000000 = (59541689933925530053 : Int) * 7461383196875000000 := rfl
  have hBridge13 : (q11EdgeS002G028082P05U / q11EdgeS002G028082Y) = q11EdgeS002G028082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G028082P05LogK : Int := 1
def q11EdgeS002G028082P05LogDown : Rat := ((1279489769485 : Rat) / 1099511627776)
def q11EdgeS002G028082P05LogUp : Rat := ((639744884743 : Rat) / 549755813888)
def q11EdgeS002G028082P05LogY : Rat := ((179978141709 : Rat) / 2379001397261)
theorem q11EdgeS002G028082P05LogK_exact : logRed q11EdgeS002G028082P05LogArgument = q11EdgeS002G028082P05LogK := by
  have hBridge1 : q11EdgeS002G028082P05LogArgument = N3.frac (3600885079398337386378420343777006182809) (1547185100461996014603835514158506250000) := rfl
  have hInt2 : (1547185100461996014603835514158506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-138784483139019939111513248527724029911 : Int) * 3600885079398337386378420343777006182809 + (323003998964364683638031302802230528744 : Int) * 1547185100461996014603835514158506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G028082P05LogArgument.num = (3600885079398337386378420343777006182809 : Int) ∧ q11EdgeS002G028082P05LogArgument.den = (1547185100461996014603835514158506250000 : Nat) := N3.canonical hInt2 (-138784483139019939111513248527724029911) (323003998964364683638031302802230528744) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3600885079398337386378420343777006182809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3600885079398337386378420343777006182809 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3600885079398337386378420343777006182809 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1547185100461996014603835514158506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1547185100461996014603835514158506250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1547185100461996014603835514158506250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1547185100461996014603835514158506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3094370200923992029207671028317012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3600885079398337386378420343777006182809 : Int) * 1 * (3094370200923992029207671028317012500000 : Int) = (3600885079398337386378420343777006182809 : Int) * 1547185100461996014603835514158506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G028082P05LogArgument / pow2z (1 : Int)) = N3.frac (3600885079398337386378420343777006182809) (3094370200923992029207671028317012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3094370200923992029207671028317012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3094370200923992029207671028317012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3600885079398337386378420343777006182809 : Int) * 3 ≤ (4 : Int) * 3094370200923992029207671028317012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1574825565500955957695423081937031451573 rfl
  have hBridge42 : (q11EdgeS002G028082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3094370200923992029207671028317012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3094370200923992029207671028317012499999 rfl
  have hInt45 : (2 : Int) * 3094370200923992029207671028317012500000 ≤ (3600885079398337386378420343777006182809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4613914836347028100719918974696993548427 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G028082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G028082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G028082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3600885079398337386378420343777006182809 : Int) - (Nat.log2 1547185100461996014603835514158506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G028082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G028082P05LogDown_exact : rdn (q11EdgeS002G028082P05LogArgument / pow2z q11EdgeS002G028082P05LogK) = q11EdgeS002G028082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G028082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G028082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P05LogArgument = N3.frac (3600885079398337386378420343777006182809) (1547185100461996014603835514158506250000) := rfl
  have hInt10 : (1547185100461996014603835514158506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3094370200923992029207671028317012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3600885079398337386378420343777006182809 : Int) * 1 * (3094370200923992029207671028317012500000 : Int) = (3600885079398337386378420343777006182809 : Int) * 1547185100461996014603835514158506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P05LogArgument / pow2z q11EdgeS002G028082P05LogK) = N3.frac (3600885079398337386378420343777006182809) (3094370200923992029207671028317012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3094370200923992029207671028317012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1279489769485 : Int) * 3094370200923992029207671028317012500000 ≤ (3600885079398337386378420343777006182809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2085246948074010490762348891476255602784 rfl
  have hInt18 : (3600885079398337386378420343777006182809 : Int) * 1099511627776 < ((1279489769485 : Int)+1) * 3094370200923992029207671028317012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009123252849981538445322136840756897215 rfl
  have hBridge19 : (rdn (q11EdgeS002G028082P05LogArgument / pow2z q11EdgeS002G028082P05LogK)) = N3.frac (1279489769485) 1099511627776 := root129_rdn_cert (1279489769485 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082P05LogDown = N3.frac (1279489769485) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1279489769485 : Int) * 1099511627776 = (1279489769485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G028082P05LogArgument / pow2z q11EdgeS002G028082P05LogK)) = q11EdgeS002G028082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082P05LogUp_exact : rup (q11EdgeS002G028082P05LogArgument / pow2z q11EdgeS002G028082P05LogK) = q11EdgeS002G028082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G028082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G028082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P05LogArgument = N3.frac (3600885079398337386378420343777006182809) (1547185100461996014603835514158506250000) := rfl
  have hInt10 : (1547185100461996014603835514158506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3094370200923992029207671028317012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3600885079398337386378420343777006182809 : Int) * 1 * (3094370200923992029207671028317012500000 : Int) = (3600885079398337386378420343777006182809 : Int) * 1547185100461996014603835514158506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P05LogArgument / pow2z q11EdgeS002G028082P05LogK) = N3.frac (3600885079398337386378420343777006182809) (3094370200923992029207671028317012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3094370200923992029207671028317012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1279489769486 : Int)-1) * 3094370200923992029207671028317012500000 < (3600885079398337386378420343777006182809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2085246948074010490762348891476255602783 rfl
  have hInt18 : (3600885079398337386378420343777006182809 : Int) * 1099511627776 ≤ (1279489769486 : Int) * 3094370200923992029207671028317012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1009123252849981538445322136840756897216 rfl
  have hBridge19 : (rup (q11EdgeS002G028082P05LogArgument / pow2z q11EdgeS002G028082P05LogK)) = N3.frac (1279489769486) 1099511627776 := root129_rup_cert (1279489769486 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082P05LogUp = N3.frac (639744884743) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1279489769486 : Int) * 549755813888 = (639744884743 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G028082P05LogArgument / pow2z q11EdgeS002G028082P05LogK)) = q11EdgeS002G028082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082P05LogY_exact : logCoordinate q11EdgeS002G028082P05LogDown = q11EdgeS002G028082P05LogY := by
  have hBridge1 : q11EdgeS002G028082P05LogDown = N3.frac (1279489769485) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1279489769485 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (179978141709 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G028082P05LogDown - (1 : Rat)) = N3.frac (179978141709) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1279489769485 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2379001397261 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G028082P05LogDown + (1 : Rat)) = N3.frac (2379001397261) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (179978141709 : Int) * 1099511627776 * (2379001397261 : Int) = (179978141709 : Int) * 1099511627776 * (2379001397261 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G028082P05LogDown - (1 : Rat)) / (q11EdgeS002G028082P05LogDown + (1 : Rat))) = N3.frac (179978141709) (2379001397261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G028082P05LogDown = ((q11EdgeS002G028082P05LogDown - (1 : Rat)) / (q11EdgeS002G028082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G028082P05LogDown = N3.frac (179978141709) (2379001397261) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G028082P05LogY = N3.frac (179978141709) (2379001397261) := rfl
  have hInt23 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (179978141709 : Int) * 2379001397261 = (179978141709 : Int) * 2379001397261 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G028082P05LogDown = q11EdgeS002G028082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G028082P05LogH0 : Rat := ((2239949886700839359547831911230338484751493095652650385151942184221722274724957764456456115460814902849037008176271781852716652 : Rat) / 2235670007633371315805566702462734707107559402596159489997248687199448028291344238131322773486929936669870246111519553427821385)
def q11EdgeS002G028082P05LogH1 : Rat := ((396381362096191065308421121203416510872201158255431490155961069252887269273507110860768448118584611521 : Rat) / 1185057876362500821478969570601702784192909611860887747428776166303370955281439079653746168620034147555)
def q11EdgeS002G028082P05LogH2 : Rat := ((14016469561965046886981793551291886684182761426069286726951387764828128102752 : Rat) / 69795739359953696707884406293405913571058715845243077356273218774312619260985)
def q11EdgeS002G028082P05LogH3 : Rat := ((353923544590764777234350546752286375834912009269031 : Rat) / 2466434085610405593889227222824974481707890628595357)
def q11EdgeS002G028082P05LogH4 : Rat := ((62547653313304917690289460 : Rat) / 560305117168809243491909979)
def q11EdgeS002G028082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082P05LogP1 : Rat := ((32392131493024885440681 : Rat) / 5659647648169790338302121)
def q11EdgeS002G028082P05LogP2 : Rat := ((1049250182661414593982601026218623887569743761 : Rat) / 32031611501433838881678275621103564697505073098641)
def q11EdgeS002G028082P05LogP3 : Rat := ((33987449885848921278853768043016507249054041405119931644614735341241 : Rat) / 181287634701178433007491964398456918366386274922709291834475892920292517561)
def q11EdgeS002G028082P05LogP4 : Rat := ((1100925945815011890664869728319724737285254029805161450108282682447505532572245967198425121 : Rat) / 1026024135378788590025081879308833579387800529749686361410195814981273554356224311388524821316046881)
def q11EdgeS002G028082P05LogP5 : Rat := ((35661338000922655243093752734052159908983521479108891360136784289508659890646012850657597282310093533105265747401 : Rat) / 5806935084762003417676796629773336901578076370379635038953892694024540333224270748393046164901116718623039600289661177734601)
def q11EdgeS002G028082P05LogP6 : Rat := ((1155146749743091852068425770548566845711042076315659997185777188868623448893503309461013137987592195874485631343787767800178688715420081 : Rat) / 32865206495547914755162639914458872677206374628474042953672028598856463675751826495742073216925243557091783717008788075750222334220596702763493388721)
theorem q11EdgeS002G028082P05LogH6_exact : hsum (q11EdgeS002G028082P05LogY ^ 2) 6 0 = q11EdgeS002G028082P05LogH6 := by
  have hBridge1 : q11EdgeS002G028082P05LogY = N3.frac (179978141709) (2379001397261) := rfl
  have hInt2 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179978141709 : Int) * (179978141709 : Int) * (5659647648169790338302121 : Int) = (32392131493024885440681 : Int) * 2379001397261 * 2379001397261 := rfl
  have hBridge6 : (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) = N3.frac (32392131493024885440681) (5659647648169790338302121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P05LogY ^ 2) = (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) := pow_two q11EdgeS002G028082P05LogY
  have hBridge8 : (q11EdgeS002G028082P05LogY ^ 2) = N3.frac (32392131493024885440681) (5659647648169790338302121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G028082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G028082P05LogH5_exact : hsum (q11EdgeS002G028082P05LogY ^ 2) 5 1 = q11EdgeS002G028082P05LogH5 := by
  have hBridge1 : q11EdgeS002G028082P05LogY = N3.frac (179978141709) (2379001397261) := rfl
  have hInt2 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179978141709 : Int) * (179978141709 : Int) * (5659647648169790338302121 : Int) = (32392131493024885440681 : Int) * 2379001397261 * 2379001397261 := rfl
  have hBridge6 : (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) = N3.frac (32392131493024885440681) (5659647648169790338302121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P05LogY ^ 2) = (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) := pow_two q11EdgeS002G028082P05LogY
  have hBridge8 : (q11EdgeS002G028082P05LogY ^ 2) = N3.frac (32392131493024885440681) (5659647648169790338302121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32392131493024885440681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5659647648169790338302121 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G028082P05LogY ^ 2) * q11EdgeS002G028082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082P05LogY ^ 2) * q11EdgeS002G028082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082P05LogY ^ 2) * q11EdgeS002G028082P05LogH6)) = q11EdgeS002G028082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P05LogY ^ 2) 5 0 q11EdgeS002G028082P05LogH6 q11EdgeS002G028082P05LogH5 q11EdgeS002G028082P05LogH6_exact hBridge32
theorem q11EdgeS002G028082P05LogH4_exact : hsum (q11EdgeS002G028082P05LogY ^ 2) 4 2 = q11EdgeS002G028082P05LogH4 := by
  have hBridge1 : q11EdgeS002G028082P05LogY = N3.frac (179978141709) (2379001397261) := rfl
  have hInt2 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179978141709 : Int) * (179978141709 : Int) * (5659647648169790338302121 : Int) = (32392131493024885440681 : Int) * 2379001397261 * 2379001397261 := rfl
  have hBridge6 : (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) = N3.frac (32392131493024885440681) (5659647648169790338302121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P05LogY ^ 2) = (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) := pow_two q11EdgeS002G028082P05LogY
  have hBridge8 : (q11EdgeS002G028082P05LogY ^ 2) = N3.frac (32392131493024885440681) (5659647648169790338302121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P05LogH4 = N3.frac (62547653313304917690289460) (560305117168809243491909979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62256124129867693721323331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32392131493024885440681 : Int) * (1 : Int) * (62256124129867693721323331 : Int) = (32392131493024885440681 : Int) * 5659647648169790338302121 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G028082P05LogY ^ 2) * q11EdgeS002G028082P05LogH5) = N3.frac (32392131493024885440681) (62256124129867693721323331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62256124129867693721323331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (560305117168809243491909979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62256124129867693721323331 + (32392131493024885440681 : Int) * 9) * (560305117168809243491909979 : Int) = (62547653313304917690289460 : Int) * 9 * 62256124129867693721323331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082P05LogY ^ 2) * q11EdgeS002G028082P05LogH5)) = N3.frac (62547653313304917690289460) (560305117168809243491909979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (560305117168809243491909979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (560305117168809243491909979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62547653313304917690289460 : Int) * 560305117168809243491909979 = (62547653313304917690289460 : Int) * 560305117168809243491909979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082P05LogY ^ 2) * q11EdgeS002G028082P05LogH5)) = q11EdgeS002G028082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P05LogY ^ 2) 4 1 q11EdgeS002G028082P05LogH5 q11EdgeS002G028082P05LogH4 q11EdgeS002G028082P05LogH5_exact hBridge32
theorem q11EdgeS002G028082P05LogH3_exact : hsum (q11EdgeS002G028082P05LogY ^ 2) 3 3 = q11EdgeS002G028082P05LogH3 := by
  have hBridge1 : q11EdgeS002G028082P05LogY = N3.frac (179978141709) (2379001397261) := rfl
  have hInt2 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179978141709 : Int) * (179978141709 : Int) * (5659647648169790338302121 : Int) = (32392131493024885440681 : Int) * 2379001397261 * 2379001397261 := rfl
  have hBridge6 : (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) = N3.frac (32392131493024885440681) (5659647648169790338302121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P05LogY ^ 2) = (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) := pow_two q11EdgeS002G028082P05LogY
  have hBridge8 : (q11EdgeS002G028082P05LogY ^ 2) = N3.frac (32392131493024885440681) (5659647648169790338302121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P05LogH3 = N3.frac (353923544590764777234350546752286375834912009269031) (2466434085610405593889227222824974481707890628595357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P05LogH4 = N3.frac (62547653313304917690289460) (560305117168809243491909979) := rfl
  have hInt19 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (560305117168809243491909979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (352347726515772227698461031832139211672555804085051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32392131493024885440681 : Int) * (62547653313304917690289460 : Int) * (352347726515772227698461031832139211672555804085051 : Int) = (225116867856078505127073560021023451765172169140 : Int) * 5659647648169790338302121 * 560305117168809243491909979 := rfl
  have hBridge23 : ((q11EdgeS002G028082P05LogY ^ 2) * q11EdgeS002G028082P05LogH4) = N3.frac (225116867856078505127073560021023451765172169140) (352347726515772227698461031832139211672555804085051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (352347726515772227698461031832139211672555804085051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2466434085610405593889227222824974481707890628595357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 352347726515772227698461031832139211672555804085051 + (225116867856078505127073560021023451765172169140 : Int) * 7) * (2466434085610405593889227222824974481707890628595357 : Int) = (353923544590764777234350546752286375834912009269031 : Int) * 7 * 352347726515772227698461031832139211672555804085051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082P05LogY ^ 2) * q11EdgeS002G028082P05LogH4)) = N3.frac (353923544590764777234350546752286375834912009269031) (2466434085610405593889227222824974481707890628595357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2466434085610405593889227222824974481707890628595357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2466434085610405593889227222824974481707890628595357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (353923544590764777234350546752286375834912009269031 : Int) * 2466434085610405593889227222824974481707890628595357 = (353923544590764777234350546752286375834912009269031 : Int) * 2466434085610405593889227222824974481707890628595357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082P05LogY ^ 2) * q11EdgeS002G028082P05LogH4)) = q11EdgeS002G028082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P05LogY ^ 2) 3 2 q11EdgeS002G028082P05LogH4 q11EdgeS002G028082P05LogH3 q11EdgeS002G028082P05LogH4_exact hBridge32
theorem q11EdgeS002G028082P05LogH2_exact : hsum (q11EdgeS002G028082P05LogY ^ 2) 2 4 = q11EdgeS002G028082P05LogH2 := by
  have hBridge1 : q11EdgeS002G028082P05LogY = N3.frac (179978141709) (2379001397261) := rfl
  have hInt2 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179978141709 : Int) * (179978141709 : Int) * (5659647648169790338302121 : Int) = (32392131493024885440681 : Int) * 2379001397261 * 2379001397261 := rfl
  have hBridge6 : (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) = N3.frac (32392131493024885440681) (5659647648169790338302121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P05LogY ^ 2) = (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) := pow_two q11EdgeS002G028082P05LogY
  have hBridge8 : (q11EdgeS002G028082P05LogY ^ 2) = N3.frac (32392131493024885440681) (5659647648169790338302121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P05LogH2 = N3.frac (14016469561965046886981793551291886684182761426069286726951387764828128102752) (69795739359953696707884406293405913571058715845243077356273218774312619260985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P05LogH3 = N3.frac (353923544590764777234350546752286375834912009269031) (2466434085610405593889227222824974481707890628595357) := rfl
  have hInt19 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2466434085610405593889227222824974481707890628595357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13959147871990739341576881258681182714211743169048615471254643754862523852197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32392131493024885440681 : Int) * (353923544590764777234350546752286375834912009269031 : Int) * (13959147871990739341576881258681182714211743169048615471254643754862523852197 : Int) = (11464337994861509080982458522140793994203651404134251139348801993120850111 : Int) * 5659647648169790338302121 * 2466434085610405593889227222824974481707890628595357 := rfl
  have hBridge23 : ((q11EdgeS002G028082P05LogY ^ 2) * q11EdgeS002G028082P05LogH3) = N3.frac (11464337994861509080982458522140793994203651404134251139348801993120850111) (13959147871990739341576881258681182714211743169048615471254643754862523852197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13959147871990739341576881258681182714211743169048615471254643754862523852197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69795739359953696707884406293405913571058715845243077356273218774312619260985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13959147871990739341576881258681182714211743169048615471254643754862523852197 + (11464337994861509080982458522140793994203651404134251139348801993120850111 : Int) * 5) * (69795739359953696707884406293405913571058715845243077356273218774312619260985 : Int) = (14016469561965046886981793551291886684182761426069286726951387764828128102752 : Int) * 5 * 13959147871990739341576881258681182714211743169048615471254643754862523852197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082P05LogY ^ 2) * q11EdgeS002G028082P05LogH3)) = N3.frac (14016469561965046886981793551291886684182761426069286726951387764828128102752) (69795739359953696707884406293405913571058715845243077356273218774312619260985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69795739359953696707884406293405913571058715845243077356273218774312619260985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69795739359953696707884406293405913571058715845243077356273218774312619260985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14016469561965046886981793551291886684182761426069286726951387764828128102752 : Int) * 69795739359953696707884406293405913571058715845243077356273218774312619260985 = (14016469561965046886981793551291886684182761426069286726951387764828128102752 : Int) * 69795739359953696707884406293405913571058715845243077356273218774312619260985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082P05LogY ^ 2) * q11EdgeS002G028082P05LogH3)) = q11EdgeS002G028082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P05LogY ^ 2) 2 3 q11EdgeS002G028082P05LogH3 q11EdgeS002G028082P05LogH2 q11EdgeS002G028082P05LogH3_exact hBridge32
theorem q11EdgeS002G028082P05LogH1_exact : hsum (q11EdgeS002G028082P05LogY ^ 2) 1 5 = q11EdgeS002G028082P05LogH1 := by
  have hBridge1 : q11EdgeS002G028082P05LogY = N3.frac (179978141709) (2379001397261) := rfl
  have hInt2 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179978141709 : Int) * (179978141709 : Int) * (5659647648169790338302121 : Int) = (32392131493024885440681 : Int) * 2379001397261 * 2379001397261 := rfl
  have hBridge6 : (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) = N3.frac (32392131493024885440681) (5659647648169790338302121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P05LogY ^ 2) = (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) := pow_two q11EdgeS002G028082P05LogY
  have hBridge8 : (q11EdgeS002G028082P05LogY ^ 2) = N3.frac (32392131493024885440681) (5659647648169790338302121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P05LogH1 = N3.frac (396381362096191065308421121203416510872201158255431490155961069252887269273507110860768448118584611521) (1185057876362500821478969570601702784192909611860887747428776166303370955281439079653746168620034147555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P05LogH2 = N3.frac (14016469561965046886981793551291886684182761426069286726951387764828128102752) (69795739359953696707884406293405913571058715845243077356273218774312619260985) := rfl
  have hInt19 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69795739359953696707884406293405913571058715845243077356273218774312619260985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (395019292120833607159656523533900928064303203953629249142925388767790318427146359884582056206678049185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32392131493024885440681 : Int) * (14016469561965046886981793551291886684182761426069286726951387764828128102752 : Int) * (395019292120833607159656523533900928064303203953629249142925388767790318427146359884582056206678049185 : Int) = (454023325119152716254865889838527602632651433934080337678560161698983615453583658728797303968854112 : Int) * 5659647648169790338302121 * 69795739359953696707884406293405913571058715845243077356273218774312619260985 := rfl
  have hBridge23 : ((q11EdgeS002G028082P05LogY ^ 2) * q11EdgeS002G028082P05LogH2) = N3.frac (454023325119152716254865889838527602632651433934080337678560161698983615453583658728797303968854112) (395019292120833607159656523533900928064303203953629249142925388767790318427146359884582056206678049185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (395019292120833607159656523533900928064303203953629249142925388767790318427146359884582056206678049185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1185057876362500821478969570601702784192909611860887747428776166303370955281439079653746168620034147555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 395019292120833607159656523533900928064303203953629249142925388767790318427146359884582056206678049185 + (454023325119152716254865889838527602632651433934080337678560161698983615453583658728797303968854112 : Int) * 3) * (1185057876362500821478969570601702784192909611860887747428776166303370955281439079653746168620034147555 : Int) = (396381362096191065308421121203416510872201158255431490155961069252887269273507110860768448118584611521 : Int) * 3 * 395019292120833607159656523533900928064303203953629249142925388767790318427146359884582056206678049185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082P05LogY ^ 2) * q11EdgeS002G028082P05LogH2)) = N3.frac (396381362096191065308421121203416510872201158255431490155961069252887269273507110860768448118584611521) (1185057876362500821478969570601702784192909611860887747428776166303370955281439079653746168620034147555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1185057876362500821478969570601702784192909611860887747428776166303370955281439079653746168620034147555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1185057876362500821478969570601702784192909611860887747428776166303370955281439079653746168620034147555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (396381362096191065308421121203416510872201158255431490155961069252887269273507110860768448118584611521 : Int) * 1185057876362500821478969570601702784192909611860887747428776166303370955281439079653746168620034147555 = (396381362096191065308421121203416510872201158255431490155961069252887269273507110860768448118584611521 : Int) * 1185057876362500821478969570601702784192909611860887747428776166303370955281439079653746168620034147555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082P05LogY ^ 2) * q11EdgeS002G028082P05LogH2)) = q11EdgeS002G028082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P05LogY ^ 2) 1 4 q11EdgeS002G028082P05LogH2 q11EdgeS002G028082P05LogH1 q11EdgeS002G028082P05LogH2_exact hBridge32
theorem q11EdgeS002G028082P05LogH0_exact : hsum (q11EdgeS002G028082P05LogY ^ 2) 0 6 = q11EdgeS002G028082P05LogH0 := by
  have hBridge1 : q11EdgeS002G028082P05LogY = N3.frac (179978141709) (2379001397261) := rfl
  have hInt2 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179978141709 : Int) * (179978141709 : Int) * (5659647648169790338302121 : Int) = (32392131493024885440681 : Int) * 2379001397261 * 2379001397261 := rfl
  have hBridge6 : (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) = N3.frac (32392131493024885440681) (5659647648169790338302121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P05LogY ^ 2) = (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) := pow_two q11EdgeS002G028082P05LogY
  have hBridge8 : (q11EdgeS002G028082P05LogY ^ 2) = N3.frac (32392131493024885440681) (5659647648169790338302121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P05LogH0 = N3.frac (2239949886700839359547831911230338484751493095652650385151942184221722274724957764456456115460814902849037008176271781852716652) (2235670007633371315805566702462734707107559402596159489997248687199448028291344238131322773486929936669870246111519553427821385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P05LogH1 = N3.frac (396381362096191065308421121203416510872201158255431490155961069252887269273507110860768448118584611521) (1185057876362500821478969570601702784192909611860887747428776166303370955281439079653746168620034147555) := rfl
  have hInt19 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1185057876362500821478969570601702784192909611860887747428776166303370955281439079653746168620034147555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2235670007633371315805566702462734707107559402596159489997248687199448028291344238131322773486929936669870246111519553427821385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32392131493024885440681 : Int) * (396381362096191065308421121203416510872201158255431490155961069252887269273507110860768448118584611521 : Int) * (2235670007633371315805566702462734707107559402596159489997248687199448028291344238131322773486929936669870246111519553427821385 : Int) = (4279879067468043742265208767603777643933693056490895154693497022274246433613526325133341973884966179166762064752228424895267 : Int) * 5659647648169790338302121 * 1185057876362500821478969570601702784192909611860887747428776166303370955281439079653746168620034147555 := rfl
  have hBridge23 : ((q11EdgeS002G028082P05LogY ^ 2) * q11EdgeS002G028082P05LogH1) = N3.frac (4279879067468043742265208767603777643933693056490895154693497022274246433613526325133341973884966179166762064752228424895267) (2235670007633371315805566702462734707107559402596159489997248687199448028291344238131322773486929936669870246111519553427821385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2235670007633371315805566702462734707107559402596159489997248687199448028291344238131322773486929936669870246111519553427821385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2235670007633371315805566702462734707107559402596159489997248687199448028291344238131322773486929936669870246111519553427821385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2235670007633371315805566702462734707107559402596159489997248687199448028291344238131322773486929936669870246111519553427821385 + (4279879067468043742265208767603777643933693056490895154693497022274246433613526325133341973884966179166762064752228424895267 : Int) * 1) * (2235670007633371315805566702462734707107559402596159489997248687199448028291344238131322773486929936669870246111519553427821385 : Int) = (2239949886700839359547831911230338484751493095652650385151942184221722274724957764456456115460814902849037008176271781852716652 : Int) * 1 * 2235670007633371315805566702462734707107559402596159489997248687199448028291344238131322773486929936669870246111519553427821385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082P05LogY ^ 2) * q11EdgeS002G028082P05LogH1)) = N3.frac (2239949886700839359547831911230338484751493095652650385151942184221722274724957764456456115460814902849037008176271781852716652) (2235670007633371315805566702462734707107559402596159489997248687199448028291344238131322773486929936669870246111519553427821385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2235670007633371315805566702462734707107559402596159489997248687199448028291344238131322773486929936669870246111519553427821385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2235670007633371315805566702462734707107559402596159489997248687199448028291344238131322773486929936669870246111519553427821385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2239949886700839359547831911230338484751493095652650385151942184221722274724957764456456115460814902849037008176271781852716652 : Int) * 2235670007633371315805566702462734707107559402596159489997248687199448028291344238131322773486929936669870246111519553427821385 = (2239949886700839359547831911230338484751493095652650385151942184221722274724957764456456115460814902849037008176271781852716652 : Int) * 2235670007633371315805566702462734707107559402596159489997248687199448028291344238131322773486929936669870246111519553427821385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082P05LogY ^ 2) * q11EdgeS002G028082P05LogH1)) = q11EdgeS002G028082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P05LogY ^ 2) 0 5 q11EdgeS002G028082P05LogH1 q11EdgeS002G028082P05LogH0 q11EdgeS002G028082P05LogH1_exact hBridge32
theorem q11EdgeS002G028082P05LogP0_exact : (q11EdgeS002G028082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G028082P05LogP0 := by
  have hBridge1 : q11EdgeS002G028082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G028082P05LogP1_exact : (q11EdgeS002G028082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G028082P05LogP1 := by
  have hBridge1 : q11EdgeS002G028082P05LogP1 = N3.frac (32392131493024885440681) (5659647648169790338302121) := rfl
  have hBridge2 : q11EdgeS002G028082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082P05LogY = N3.frac (179978141709) (2379001397261) := rfl
  have hInt4 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179978141709 : Int) * (179978141709 : Int) * (5659647648169790338302121 : Int) = (32392131493024885440681 : Int) * 2379001397261 * 2379001397261 := rfl
  have hBridge8 : (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) = N3.frac (32392131493024885440681) (5659647648169790338302121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P05LogY ^ 2) = (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) := pow_two q11EdgeS002G028082P05LogY
  have hBridge10 : (q11EdgeS002G028082P05LogY ^ 2) = N3.frac (32392131493024885440681) (5659647648169790338302121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32392131493024885440681 : Int) * (5659647648169790338302121 : Int) = (32392131493024885440681 : Int) * 1 * 5659647648169790338302121 := rfl
  have hBridge15 : (q11EdgeS002G028082P05LogP0 * (q11EdgeS002G028082P05LogY ^ 2)) = N3.frac (32392131493024885440681) (5659647648169790338302121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32392131493024885440681 : Int) * 5659647648169790338302121 = (32392131493024885440681 : Int) * 5659647648169790338302121 := rfl
  have hBridge19 : (q11EdgeS002G028082P05LogP0 * (q11EdgeS002G028082P05LogY ^ 2)) = q11EdgeS002G028082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P05LogY ^ 2) 0 q11EdgeS002G028082P05LogP0 q11EdgeS002G028082P05LogP1 q11EdgeS002G028082P05LogP0_exact hBridge19
theorem q11EdgeS002G028082P05LogP2_exact : (q11EdgeS002G028082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G028082P05LogP2 := by
  have hBridge1 : q11EdgeS002G028082P05LogP2 = N3.frac (1049250182661414593982601026218623887569743761) (32031611501433838881678275621103564697505073098641) := rfl
  have hBridge2 : q11EdgeS002G028082P05LogP1 = N3.frac (32392131493024885440681) (5659647648169790338302121) := rfl
  have hBridge3 : q11EdgeS002G028082P05LogY = N3.frac (179978141709) (2379001397261) := rfl
  have hInt4 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179978141709 : Int) * (179978141709 : Int) * (5659647648169790338302121 : Int) = (32392131493024885440681 : Int) * 2379001397261 * 2379001397261 := rfl
  have hBridge8 : (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) = N3.frac (32392131493024885440681) (5659647648169790338302121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P05LogY ^ 2) = (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) := pow_two q11EdgeS002G028082P05LogY
  have hBridge10 : (q11EdgeS002G028082P05LogY ^ 2) = N3.frac (32392131493024885440681) (5659647648169790338302121) := hBridge9.trans hBridge8
  have hInt11 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32031611501433838881678275621103564697505073098641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32392131493024885440681 : Int) * (32392131493024885440681 : Int) * (32031611501433838881678275621103564697505073098641 : Int) = (1049250182661414593982601026218623887569743761 : Int) * 5659647648169790338302121 * 5659647648169790338302121 := rfl
  have hBridge15 : (q11EdgeS002G028082P05LogP1 * (q11EdgeS002G028082P05LogY ^ 2)) = N3.frac (1049250182661414593982601026218623887569743761) (32031611501433838881678275621103564697505073098641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32031611501433838881678275621103564697505073098641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32031611501433838881678275621103564697505073098641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1049250182661414593982601026218623887569743761 : Int) * 32031611501433838881678275621103564697505073098641 = (1049250182661414593982601026218623887569743761 : Int) * 32031611501433838881678275621103564697505073098641 := rfl
  have hBridge19 : (q11EdgeS002G028082P05LogP1 * (q11EdgeS002G028082P05LogY ^ 2)) = q11EdgeS002G028082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P05LogY ^ 2) 1 q11EdgeS002G028082P05LogP1 q11EdgeS002G028082P05LogP2 q11EdgeS002G028082P05LogP1_exact hBridge19
theorem q11EdgeS002G028082P05LogP3_exact : (q11EdgeS002G028082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G028082P05LogP3 := by
  have hBridge1 : q11EdgeS002G028082P05LogP3 = N3.frac (33987449885848921278853768043016507249054041405119931644614735341241) (181287634701178433007491964398456918366386274922709291834475892920292517561) := rfl
  have hBridge2 : q11EdgeS002G028082P05LogP2 = N3.frac (1049250182661414593982601026218623887569743761) (32031611501433838881678275621103564697505073098641) := rfl
  have hBridge3 : q11EdgeS002G028082P05LogY = N3.frac (179978141709) (2379001397261) := rfl
  have hInt4 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179978141709 : Int) * (179978141709 : Int) * (5659647648169790338302121 : Int) = (32392131493024885440681 : Int) * 2379001397261 * 2379001397261 := rfl
  have hBridge8 : (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) = N3.frac (32392131493024885440681) (5659647648169790338302121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P05LogY ^ 2) = (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) := pow_two q11EdgeS002G028082P05LogY
  have hBridge10 : (q11EdgeS002G028082P05LogY ^ 2) = N3.frac (32392131493024885440681) (5659647648169790338302121) := hBridge9.trans hBridge8
  have hInt11 : (32031611501433838881678275621103564697505073098641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181287634701178433007491964398456918366386274922709291834475892920292517561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1049250182661414593982601026218623887569743761 : Int) * (32392131493024885440681 : Int) * (181287634701178433007491964398456918366386274922709291834475892920292517561 : Int) = (33987449885848921278853768043016507249054041405119931644614735341241 : Int) * 32031611501433838881678275621103564697505073098641 * 5659647648169790338302121 := rfl
  have hBridge15 : (q11EdgeS002G028082P05LogP2 * (q11EdgeS002G028082P05LogY ^ 2)) = N3.frac (33987449885848921278853768043016507249054041405119931644614735341241) (181287634701178433007491964398456918366386274922709291834475892920292517561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181287634701178433007491964398456918366386274922709291834475892920292517561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181287634701178433007491964398456918366386274922709291834475892920292517561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33987449885848921278853768043016507249054041405119931644614735341241 : Int) * 181287634701178433007491964398456918366386274922709291834475892920292517561 = (33987449885848921278853768043016507249054041405119931644614735341241 : Int) * 181287634701178433007491964398456918366386274922709291834475892920292517561 := rfl
  have hBridge19 : (q11EdgeS002G028082P05LogP2 * (q11EdgeS002G028082P05LogY ^ 2)) = q11EdgeS002G028082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P05LogY ^ 2) 2 q11EdgeS002G028082P05LogP2 q11EdgeS002G028082P05LogP3 q11EdgeS002G028082P05LogP2_exact hBridge19
theorem q11EdgeS002G028082P05LogP4_exact : (q11EdgeS002G028082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G028082P05LogP4 := by
  have hBridge1 : q11EdgeS002G028082P05LogP4 = N3.frac (1100925945815011890664869728319724737285254029805161450108282682447505532572245967198425121) (1026024135378788590025081879308833579387800529749686361410195814981273554356224311388524821316046881) := rfl
  have hBridge2 : q11EdgeS002G028082P05LogP3 = N3.frac (33987449885848921278853768043016507249054041405119931644614735341241) (181287634701178433007491964398456918366386274922709291834475892920292517561) := rfl
  have hBridge3 : q11EdgeS002G028082P05LogY = N3.frac (179978141709) (2379001397261) := rfl
  have hInt4 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179978141709 : Int) * (179978141709 : Int) * (5659647648169790338302121 : Int) = (32392131493024885440681 : Int) * 2379001397261 * 2379001397261 := rfl
  have hBridge8 : (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) = N3.frac (32392131493024885440681) (5659647648169790338302121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P05LogY ^ 2) = (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) := pow_two q11EdgeS002G028082P05LogY
  have hBridge10 : (q11EdgeS002G028082P05LogY ^ 2) = N3.frac (32392131493024885440681) (5659647648169790338302121) := hBridge9.trans hBridge8
  have hInt11 : (181287634701178433007491964398456918366386274922709291834475892920292517561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1026024135378788590025081879308833579387800529749686361410195814981273554356224311388524821316046881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33987449885848921278853768043016507249054041405119931644614735341241 : Int) * (32392131493024885440681 : Int) * (1026024135378788590025081879308833579387800529749686361410195814981273554356224311388524821316046881 : Int) = (1100925945815011890664869728319724737285254029805161450108282682447505532572245967198425121 : Int) * 181287634701178433007491964398456918366386274922709291834475892920292517561 * 5659647648169790338302121 := rfl
  have hBridge15 : (q11EdgeS002G028082P05LogP3 * (q11EdgeS002G028082P05LogY ^ 2)) = N3.frac (1100925945815011890664869728319724737285254029805161450108282682447505532572245967198425121) (1026024135378788590025081879308833579387800529749686361410195814981273554356224311388524821316046881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1026024135378788590025081879308833579387800529749686361410195814981273554356224311388524821316046881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1026024135378788590025081879308833579387800529749686361410195814981273554356224311388524821316046881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1100925945815011890664869728319724737285254029805161450108282682447505532572245967198425121 : Int) * 1026024135378788590025081879308833579387800529749686361410195814981273554356224311388524821316046881 = (1100925945815011890664869728319724737285254029805161450108282682447505532572245967198425121 : Int) * 1026024135378788590025081879308833579387800529749686361410195814981273554356224311388524821316046881 := rfl
  have hBridge19 : (q11EdgeS002G028082P05LogP3 * (q11EdgeS002G028082P05LogY ^ 2)) = q11EdgeS002G028082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P05LogY ^ 2) 3 q11EdgeS002G028082P05LogP3 q11EdgeS002G028082P05LogP4 q11EdgeS002G028082P05LogP3_exact hBridge19
theorem q11EdgeS002G028082P05LogP5_exact : (q11EdgeS002G028082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G028082P05LogP5 := by
  have hBridge1 : q11EdgeS002G028082P05LogP5 = N3.frac (35661338000922655243093752734052159908983521479108891360136784289508659890646012850657597282310093533105265747401) (5806935084762003417676796629773336901578076370379635038953892694024540333224270748393046164901116718623039600289661177734601) := rfl
  have hBridge2 : q11EdgeS002G028082P05LogP4 = N3.frac (1100925945815011890664869728319724737285254029805161450108282682447505532572245967198425121) (1026024135378788590025081879308833579387800529749686361410195814981273554356224311388524821316046881) := rfl
  have hBridge3 : q11EdgeS002G028082P05LogY = N3.frac (179978141709) (2379001397261) := rfl
  have hInt4 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179978141709 : Int) * (179978141709 : Int) * (5659647648169790338302121 : Int) = (32392131493024885440681 : Int) * 2379001397261 * 2379001397261 := rfl
  have hBridge8 : (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) = N3.frac (32392131493024885440681) (5659647648169790338302121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P05LogY ^ 2) = (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) := pow_two q11EdgeS002G028082P05LogY
  have hBridge10 : (q11EdgeS002G028082P05LogY ^ 2) = N3.frac (32392131493024885440681) (5659647648169790338302121) := hBridge9.trans hBridge8
  have hInt11 : (1026024135378788590025081879308833579387800529749686361410195814981273554356224311388524821316046881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5806935084762003417676796629773336901578076370379635038953892694024540333224270748393046164901116718623039600289661177734601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1100925945815011890664869728319724737285254029805161450108282682447505532572245967198425121 : Int) * (32392131493024885440681 : Int) * (5806935084762003417676796629773336901578076370379635038953892694024540333224270748393046164901116718623039600289661177734601 : Int) = (35661338000922655243093752734052159908983521479108891360136784289508659890646012850657597282310093533105265747401 : Int) * 1026024135378788590025081879308833579387800529749686361410195814981273554356224311388524821316046881 * 5659647648169790338302121 := rfl
  have hBridge15 : (q11EdgeS002G028082P05LogP4 * (q11EdgeS002G028082P05LogY ^ 2)) = N3.frac (35661338000922655243093752734052159908983521479108891360136784289508659890646012850657597282310093533105265747401) (5806935084762003417676796629773336901578076370379635038953892694024540333224270748393046164901116718623039600289661177734601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5806935084762003417676796629773336901578076370379635038953892694024540333224270748393046164901116718623039600289661177734601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5806935084762003417676796629773336901578076370379635038953892694024540333224270748393046164901116718623039600289661177734601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35661338000922655243093752734052159908983521479108891360136784289508659890646012850657597282310093533105265747401 : Int) * 5806935084762003417676796629773336901578076370379635038953892694024540333224270748393046164901116718623039600289661177734601 = (35661338000922655243093752734052159908983521479108891360136784289508659890646012850657597282310093533105265747401 : Int) * 5806935084762003417676796629773336901578076370379635038953892694024540333224270748393046164901116718623039600289661177734601 := rfl
  have hBridge19 : (q11EdgeS002G028082P05LogP4 * (q11EdgeS002G028082P05LogY ^ 2)) = q11EdgeS002G028082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P05LogY ^ 2) 4 q11EdgeS002G028082P05LogP4 q11EdgeS002G028082P05LogP5 q11EdgeS002G028082P05LogP4_exact hBridge19
theorem q11EdgeS002G028082P05LogP6_exact : (q11EdgeS002G028082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G028082P05LogP6 := by
  have hBridge1 : q11EdgeS002G028082P05LogP6 = N3.frac (1155146749743091852068425770548566845711042076315659997185777188868623448893503309461013137987592195874485631343787767800178688715420081) (32865206495547914755162639914458872677206374628474042953672028598856463675751826495742073216925243557091783717008788075750222334220596702763493388721) := rfl
  have hBridge2 : q11EdgeS002G028082P05LogP5 = N3.frac (35661338000922655243093752734052159908983521479108891360136784289508659890646012850657597282310093533105265747401) (5806935084762003417676796629773336901578076370379635038953892694024540333224270748393046164901116718623039600289661177734601) := rfl
  have hBridge3 : q11EdgeS002G028082P05LogY = N3.frac (179978141709) (2379001397261) := rfl
  have hInt4 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179978141709 : Int) * (179978141709 : Int) * (5659647648169790338302121 : Int) = (32392131493024885440681 : Int) * 2379001397261 * 2379001397261 := rfl
  have hBridge8 : (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) = N3.frac (32392131493024885440681) (5659647648169790338302121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P05LogY ^ 2) = (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) := pow_two q11EdgeS002G028082P05LogY
  have hBridge10 : (q11EdgeS002G028082P05LogY ^ 2) = N3.frac (32392131493024885440681) (5659647648169790338302121) := hBridge9.trans hBridge8
  have hInt11 : (5806935084762003417676796629773336901578076370379635038953892694024540333224270748393046164901116718623039600289661177734601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32865206495547914755162639914458872677206374628474042953672028598856463675751826495742073216925243557091783717008788075750222334220596702763493388721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35661338000922655243093752734052159908983521479108891360136784289508659890646012850657597282310093533105265747401 : Int) * (32392131493024885440681 : Int) * (32865206495547914755162639914458872677206374628474042953672028598856463675751826495742073216925243557091783717008788075750222334220596702763493388721 : Int) = (1155146749743091852068425770548566845711042076315659997185777188868623448893503309461013137987592195874485631343787767800178688715420081 : Int) * 5806935084762003417676796629773336901578076370379635038953892694024540333224270748393046164901116718623039600289661177734601 * 5659647648169790338302121 := rfl
  have hBridge15 : (q11EdgeS002G028082P05LogP5 * (q11EdgeS002G028082P05LogY ^ 2)) = N3.frac (1155146749743091852068425770548566845711042076315659997185777188868623448893503309461013137987592195874485631343787767800178688715420081) (32865206495547914755162639914458872677206374628474042953672028598856463675751826495742073216925243557091783717008788075750222334220596702763493388721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32865206495547914755162639914458872677206374628474042953672028598856463675751826495742073216925243557091783717008788075750222334220596702763493388721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32865206495547914755162639914458872677206374628474042953672028598856463675751826495742073216925243557091783717008788075750222334220596702763493388721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1155146749743091852068425770548566845711042076315659997185777188868623448893503309461013137987592195874485631343787767800178688715420081 : Int) * 32865206495547914755162639914458872677206374628474042953672028598856463675751826495742073216925243557091783717008788075750222334220596702763493388721 = (1155146749743091852068425770548566845711042076315659997185777188868623448893503309461013137987592195874485631343787767800178688715420081 : Int) * 32865206495547914755162639914458872677206374628474042953672028598856463675751826495742073216925243557091783717008788075750222334220596702763493388721 := rfl
  have hBridge19 : (q11EdgeS002G028082P05LogP5 * (q11EdgeS002G028082P05LogY ^ 2)) = q11EdgeS002G028082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P05LogY ^ 2) 5 q11EdgeS002G028082P05LogP5 q11EdgeS002G028082P05LogP6 q11EdgeS002G028082P05LogP5_exact hBridge19
def q11EdgeS002G028082P05LogPositive : QI := ⟨((232201037927 : Rat) / 274877906944), ((464402075855 : Rat) / 549755813888)⟩
theorem q11EdgeS002G028082P05LogPositive_exact : logPos q11EdgeS002G028082P05LogArgument q11EdgeS002G028082P05LogK = q11EdgeS002G028082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G028082P05LogArgument q11EdgeS002G028082P05LogK q11EdgeS002G028082P05LogDown q11EdgeS002G028082P05LogUp q11EdgeS002G028082P05LogY q11EdgeS002G028082P05LogH0 q11EdgeS002G028082P05LogP6 q11EdgeS002G028082P05LogPositive
    q11EdgeS002G028082P05LogDown_exact q11EdgeS002G028082P05LogUp_exact q11EdgeS002G028082P05LogY_exact q11EdgeS002G028082P05LogH0_exact q11EdgeS002G028082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P05LogDown = N3.frac (1279489769485) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G028082P05LogUp = N3.frac (639744884743) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G028082P05LogY = N3.frac (179978141709) (2379001397261) := rfl
  have hBridge7 : q11EdgeS002G028082P05LogH0 = N3.frac (2239949886700839359547831911230338484751493095652650385151942184221722274724957764456456115460814902849037008176271781852716652) (2235670007633371315805566702462734707107559402596159489997248687199448028291344238131322773486929936669870246111519553427821385) := rfl
  have hBridge8 : q11EdgeS002G028082P05LogP6 = N3.frac (1155146749743091852068425770548566845711042076315659997185777188868623448893503309461013137987592195874485631343787767800178688715420081) (32865206495547914755162639914458872677206374628474042953672028598856463675751826495742073216925243557091783717008788075750222334220596702763493388721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1279489769485 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1279489769484 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G028082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2379001397261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2379001397260 rfl
  have hInt15 : (0 : Int) * 2379001397261 ≤ (179978141709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179978141709 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G028082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2235670007633371315805566702462734707107559402596159489997248687199448028291344238131322773486929936669870246111519553427821385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5318662071974300896113481278960782117992043406591821857615859779893184784293059400906358393735596124458831556778874969632709817026136226485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (179978141709 : Int) * (2239949886700839359547831911230338484751493095652650385151942184221722274724957764456456115460814902849037008176271781852716652 : Int) * (5318662071974300896113481278960782117992043406591821857615859779893184784293059400906358393735596124458831556778874969632709817026136226485 : Int) = (403142018129702160741944493883126168348640560018707802860309679928432115436490277530383902108346210421583050491734434405586172160280038268 : Int) * 2379001397261 * 2235670007633371315805566702462734707107559402596159489997248687199448028291344238131322773486929936669870246111519553427821385 := rfl
  have hBridge21 : (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogH0) = N3.frac (403142018129702160741944493883126168348640560018707802860309679928432115436490277530383902108346210421583050491734434405586172160280038268) (5318662071974300896113481278960782117992043406591821857615859779893184784293059400906358393735596124458831556778874969632709817026136226485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5318662071974300896113481278960782117992043406591821857615859779893184784293059400906358393735596124458831556778874969632709817026136226485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5318662071974300896113481278960782117992043406591821857615859779893184784293059400906358393735596124458831556778874969632709817026136226485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (403142018129702160741944493883126168348640560018707802860309679928432115436490277530383902108346210421583050491734434405586172160280038268 : Int) * (5318662071974300896113481278960782117992043406591821857615859779893184784293059400906358393735596124458831556778874969632709817026136226485 : Int) = (806284036259404321483888987766252336697281120037415605720619359856864230872980555060767804216692420843166100983468868811172344320560076536 : Int) * 1 * 5318662071974300896113481278960782117992043406591821857615859779893184784293059400906358393735596124458831556778874969632709817026136226485 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogH0)) = N3.frac (806284036259404321483888987766252336697281120037415605720619359856864230872980555060767804216692420843166100983468868811172344320560076536) (5318662071974300896113481278960782117992043406591821857615859779893184784293059400906358393735596124458831556778874969632709817026136226485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32865206495547914755162639914458872677206374628474042953672028598856463675751826495742073216925243557091783717008788075750222334220596702763493388721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (78186372174179782378306839069803067615792861067195967943055487527411879151394887278043233450130119576504091288386715043626014443942208491279520271788794817693181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (179978141709 : Int) * (1155146749743091852068425770548566845711042076315659997185777188868623448893503309461013137987592195874485631343787767800178688715420081 : Int) * (78186372174179782378306839069803067615792861067195967943055487527411879151394887278043233450130119576504091288386715043626014443942208491279520271788794817693181 : Int) = (207901165419952944695374398096337482424241069677201447589364348097496768468715257879634702959441639312800660135476566969961347233145674511682258429 : Int) * 2379001397261 * 32865206495547914755162639914458872677206374628474042953672028598856463675751826495742073216925243557091783717008788075750222334220596702763493388721 := rfl
  have hBridge31 : (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogP6) = N3.frac (207901165419952944695374398096337482424241069677201447589364348097496768468715257879634702959441639312800660135476566969961347233145674511682258429) (78186372174179782378306839069803067615792861067195967943055487527411879151394887278043233450130119576504091288386715043626014443942208491279520271788794817693181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2379001397261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (179978141709 : Int) * (179978141709 : Int) * (5659647648169790338302121 : Int) = (32392131493024885440681 : Int) * 2379001397261 * 2379001397261 := rfl
  have hBridge36 : (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) = N3.frac (32392131493024885440681) (5659647648169790338302121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G028082P05LogY ^ 2) = (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogY) := pow_two q11EdgeS002G028082P05LogY
  have hBridge38 : (q11EdgeS002G028082P05LogY ^ 2) = N3.frac (32392131493024885440681) (5659647648169790338302121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5659647648169790338302121 - (32392131493024885440681 : Int) * 1) * (5659647648169790338302121 : Int) = (5627255516676765452861440 : Int) * 1 * 5659647648169790338302121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G028082P05LogY ^ 2)) = N3.frac (5627255516676765452861440) (5659647648169790338302121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (78186372174179782378306839069803067615792861067195967943055487527411879151394887278043233450130119576504091288386715043626014443942208491279520271788794817693181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5659647648169790338302121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (77738884378848988243259696162645669834135891473141919597264970199048846689748121130698079524987498896717975187421331648075671820868148009870320688752442044579840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5627255516676765452861440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (207901165419952944695374398096337482424241069677201447589364348097496768468715257879634702959441639312800660135476566969961347233145674511682258429 : Int) * 5659647648169790338302121 * (77738884378848988243259696162645669834135891473141919597264970199048846689748121130698079524987498896717975187421331648075671820868148009870320688752442044579840 : Int) = (207901165419952944695374398096337482424241069677201447589364348097496768468715257879634702959441639312800660135476566969961347233145674511682258429 : Int) * 78186372174179782378306839069803067615792861067195967943055487527411879151394887278043233450130119576504091288386715043626014443942208491279520271788794817693181 * (5627255516676765452861440 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogP6) / ((1 : Rat) - (q11EdgeS002G028082P05LogY ^ 2))) = N3.frac (207901165419952944695374398096337482424241069677201447589364348097496768468715257879634702959441639312800660135476566969961347233145674511682258429) (77738884378848988243259696162645669834135891473141919597264970199048846689748121130698079524987498896717975187421331648075671820868148009870320688752442044579840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77738884378848988243259696162645669834135891473141919597264970199048846689748121130698079524987498896717975187421331648075671820868148009870320688752442044579840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38869442189424494121629848081322834917067945736570959798632485099524423344874060565349039762493749448358987593710665824037835910434074004935160344376221022289920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (207901165419952944695374398096337482424241069677201447589364348097496768468715257879634702959441639312800660135476566969961347233145674511682258429 : Int) * (38869442189424494121629848081322834917067945736570959798632485099524423344874060565349039762493749448358987593710665824037835910434074004935160344376221022289920 : Int) = (207901165419952944695374398096337482424241069677201447589364348097496768468715257879634702959441639312800660135476566969961347233145674511682258429 : Int) * 1 * 77738884378848988243259696162645669834135891473141919597264970199048846689748121130698079524987498896717975187421331648075671820868148009870320688752442044579840 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogP6) / ((1 : Rat) - (q11EdgeS002G028082P05LogY ^ 2)))) = N3.frac (207901165419952944695374398096337482424241069677201447589364348097496768468715257879634702959441639312800660135476566969961347233145674511682258429) (38869442189424494121629848081322834917067945736570959798632485099524423344874060565349039762493749448358987593710665824037835910434074004935160344376221022289920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G028082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G028082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G028082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G028082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((639744884743 : Int) * 1099511627776 - (1279489769485 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G028082P05LogUp - q11EdgeS002G028082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1279489769485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1279489769485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1279489769485 : Int) = (1 : Int) * 1099511627776 * (1279489769485 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G028082P05LogUp - q11EdgeS002G028082P05LogDown) / q11EdgeS002G028082P05LogDown) = N3.frac (1) (1279489769485) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5318662071974300896113481278960782117992043406591821857615859779893184784293059400906358393735596124458831556778874969632709817026136226485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38869442189424494121629848081322834917067945736570959798632485099524423344874060565349039762493749448358987593710665824037835910434074004935160344376221022289920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2992947048585686047365498302261858288614231821715963904494701352663380597555302663531876061712018707523642044715721268450913365103423698380007346516969018716323840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((806284036259404321483888987766252336697281120037415605720619359856864230872980555060767804216692420843166100983468868811172344320560076536 : Int) * 38869442189424494121629848081322834917067945736570959798632485099524423344874060565349039762493749448358987593710665824037835910434074004935160344376221022289920 - (207901165419952944695374398096337482424241069677201447589364348097496768468715257879634702959441639312800660135476566969961347233145674511682258429 : Int) * 5318662071974300896113481278960782117992043406591821857615859779893184784293059400906358393735596124458831556778874969632709817026136226485) * (2992947048585686047365498302261858288614231821715963904494701352663380597555302663531876061712018707523642044715721268450913365103423698380007346516969018716323840 : Int) = (453716629104898207198112372284698324226366178768409048534987867993868444928049396917920859370115494558312621200249440677793757960807726926191842778816991126418151 : Int) * 5318662071974300896113481278960782117992043406591821857615859779893184784293059400906358393735596124458831556778874969632709817026136226485 * 38869442189424494121629848081322834917067945736570959798632485099524423344874060565349039762493749448358987593710665824037835910434074004935160344376221022289920 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogP6) / ((1 : Rat) - (q11EdgeS002G028082P05LogY ^ 2))))) = N3.frac (453716629104898207198112372284698324226366178768409048534987867993868444928049396917920859370115494558312621200249440677793757960807726926191842778816991126418151) (2992947048585686047365498302261858288614231821715963904494701352663380597555302663531876061712018707523642044715721268450913365103423698380007346516969018716323840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G028082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2992947048585686047365498302261858288614231821715963904494701352663380597555302663531876061712018707523642044715721268450913365103423698380007346516969018716323840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (285429673060005764709997015215097264157698805018993750047178397432649669414072290757358175440980787994732098075458647580233894834844941938400969173142339584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((453716629104898207198112372284698324226366178768409048534987867993868444928049396917920859370115494558312621200249440677793757960807726926191842778816991126418151 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2992947048585686047365498302261858288614231821715963904494701352663380597555302663531876061712018707523642044715721268450913365103423698380007346516969018716323840) * (285429673060005764709997015215097264157698805018993750047178397432649669414072290757358175440980787994732098075458647580233894834844941938400969173142339584000000000000000000000 : Int) = (241114562740066160248171125013502758320746565268763953731326334373985784658844701570021428618979245872821959472313281072775117957461421613937547339609201802175769337547876046903 : Int) * 2992947048585686047365498302261858288614231821715963904494701352663380597555302663531876061712018707523642044715721268450913365103423698380007346516969018716323840 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogP6) / ((1 : Rat) - (q11EdgeS002G028082P05LogY ^ 2))))) + ((q11EdgeS002G028082P05LogK : Rat) * L2.lo)) = N3.frac (241114562740066160248171125013502758320746565268763953731326334373985784658844701570021428618979245872821959472313281072775117957461421613937547339609201802175769337547876046903) (285429673060005764709997015215097264157698805018993750047178397432649669414072290757358175440980787994732098075458647580233894834844941938400969173142339584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5318662071974300896113481278960782117992043406591821857615859779893184784293059400906358393735596124458831556778874969632709817026136226485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38869442189424494121629848081322834917067945736570959798632485099524423344874060565349039762493749448358987593710665824037835910434074004935160344376221022289920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2992947048585686047365498302261858288614231821715963904494701352663380597555302663531876061712018707523642044715721268450913365103423698380007346516969018716323840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((806284036259404321483888987766252336697281120037415605720619359856864230872980555060767804216692420843166100983468868811172344320560076536 : Int) * 38869442189424494121629848081322834917067945736570959798632485099524423344874060565349039762493749448358987593710665824037835910434074004935160344376221022289920 + (207901165419952944695374398096337482424241069677201447589364348097496768468715257879634702959441639312800660135476566969961347233145674511682258429 : Int) * 5318662071974300896113481278960782117992043406591821857615859779893184784293059400906358393735596124458831556778874969632709817026136226485) * (2992947048585686047365498302261858288614231821715963904494701352663380597555302663531876061712018707523642044715721268450913365103423698380007346516969018716323840 : Int) = (453716629104930223977587045038181411883673014740702381659718157016797207037656411420265041519828958302568375212703611979454621352121100973665747212691790194216217 : Int) * 5318662071974300896113481278960782117992043406591821857615859779893184784293059400906358393735596124458831556778874969632709817026136226485 * 38869442189424494121629848081322834917067945736570959798632485099524423344874060565349039762493749448358987593710665824037835910434074004935160344376221022289920 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogP6) / ((1 : Rat) - (q11EdgeS002G028082P05LogY ^ 2))))) = N3.frac (453716629104930223977587045038181411883673014740702381659718157016797207037656411420265041519828958302568375212703611979454621352121100973665747212691790194216217) (2992947048585686047365498302261858288614231821715963904494701352663380597555302663531876061712018707523642044715721268450913365103423698380007346516969018716323840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2992947048585686047365498302261858288614231821715963904494701352663380597555302663531876061712018707523642044715721268450913365103423698380007346516969018716323840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1279489769485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2992947048585686047365498302261858288614231821715963904494701352663380597555302663531876061712018707523642044715721268450913365103423698380007346516969018716323840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((453716629104930223977587045038181411883673014740702381659718157016797207037656411420265041519828958302568375212703611979454621352121100973665747212691790194216217 : Int) * 1279489769485 + (1 : Int) * 2992947048585686047365498302261858288614231821715963904494701352663380597555302663531876061712018707523642044715721268450913365103423698380007346516969018716323840) * (2992947048585686047365498302261858288614231821715963904494701352663380597555302663531876061712018707523642044715721268450913365103423698380007346516969018716323840 : Int) = (453716629107269396294525819617511551592892323495990183476757445920427859073298061291299768391552802097466241619166590768291796146181438309574652077459168015355161 : Int) * 2992947048585686047365498302261858288614231821715963904494701352663380597555302663531876061712018707523642044715721268450913365103423698380007346516969018716323840 * 1279489769485 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogP6) / ((1 : Rat) - (q11EdgeS002G028082P05LogY ^ 2))))) + ((q11EdgeS002G028082P05LogUp - q11EdgeS002G028082P05LogDown) / q11EdgeS002G028082P05LogDown)) = N3.frac (453716629107269396294525819617511551592892323495990183476757445920427859073298061291299768391552802097466241619166590768291796146181438309574652077459168015355161) (2992947048585686047365498302261858288614231821715963904494701352663380597555302663531876061712018707523642044715721268450913365103423698380007346516969018716323840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G028082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2992947048585686047365498302261858288614231821715963904494701352663380597555302663531876061712018707523642044715721268450913365103423698380007346516969018716323840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (285429673060005764709997015215097264157698805018993750047178397432649669414072290757358175440980787994732098075458647580233894834844941938400969173142339584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((453716629107269396294525819617511551592892323495990183476757445920427859073298061291299768391552802097466241619166590768291796146181438309574652077459168015355161 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2992947048585686047365498302261858288614231821715963904494701352663380597555302663531876061712018707523642044715721268450913365103423698380007346516969018716323840) * (285429673060005764709997015215097264157698805018993750047178397432649669414072290757358175440980787994732098075458647580233894834844941938400969173142339584000000000000000000000 : Int) = (241114562740292294462515759487436828279804529882663470145051596991886192263991430631724375245546381703003605483725822347610864744541178603591489701798075149202309840717600417737 : Int) * 2992947048585686047365498302261858288614231821715963904494701352663380597555302663531876061712018707523642044715721268450913365103423698380007346516969018716323840 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogP6) / ((1 : Rat) - (q11EdgeS002G028082P05LogY ^ 2))))) + ((q11EdgeS002G028082P05LogUp - q11EdgeS002G028082P05LogDown) / q11EdgeS002G028082P05LogDown)) + ((q11EdgeS002G028082P05LogK : Rat) * L2.hi)) = N3.frac (241114562740292294462515759487436828279804529882663470145051596991886192263991430631724375245546381703003605483725822347610864744541178603591489701798075149202309840717600417737) (285429673060005764709997015215097264157698805018993750047178397432649669414072290757358175440980787994732098075458647580233894834844941938400969173142339584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (285429673060005764709997015215097264157698805018993750047178397432649669414072290757358175440980787994732098075458647580233894834844941938400969173142339584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (928804151708 : Int) * 285429673060005764709997015215097264157698805018993750047178397432649669414072290757358175440980787994732098075458647580233894834844941938400969173142339584000000000000000000000 ≤ (241114562740066160248171125013502758320746565268763953731326334373985784658844701570021428618979245872821959472313281072775117957461421613937547339609201802175769337547876046903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38187755342077446527224190006952557187898854320850464621310776446899244170814824476062704214865812345649137758311902691776946652476361353242859162763273320374388661797653577728 rfl
  have hInt114 : (241114562740066160248171125013502758320746565268763953731326334373985784658844701570021428618979245872821959472313281072775117957461421613937547339609201802175769337547876046903 : Int) * 1099511627776 < ((928804151708 : Int)+1) * 285429673060005764709997015215097264157698805018993750047178397432649669414072290757358175440980787994732098075458647580233894834844941938400969173142339584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247241917717928318182772825208144706969799950698143285425867620985750425243257466281295471226114975649082960317146744888456948182368580585158110010379066263625611338202346422271 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogP6) / ((1 : Rat) - (q11EdgeS002G028082P05LogY ^ 2))))) + ((q11EdgeS002G028082P05LogK : Rat) * L2.lo))) = N3.frac (928804151708) 1099511627776 := root129_rdn_cert (928804151708 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (285429673060005764709997015215097264157698805018993750047178397432649669414072290757358175440980787994732098075458647580233894834844941938400969173142339584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((928804151710 : Int)-1) * 285429673060005764709997015215097264157698805018993750047178397432649669414072290757358175440980787994732098075458647580233894834844941938400969173142339584000000000000000000000 < (241114562740292294462515759487436828279804529882663470145051596991886192263991430631724375245546381703003605483725822347610864744541178603591489701798075149202309840717600417737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1395280391987621304201877980339641196264696256150083634892660403019520711794521671184052362999740118138169838291392006168745050551177000812578134273811850512119238746452262911 rfl
  have hInt118 : (241114562740292294462515759487436828279804529882663470145051596991886192263991430631724375245546381703003605483725822347610864744541178603591489701798075149202309840717600417737 : Int) * 1099511627776 ≤ (928804151710 : Int) * 285429673060005764709997015215097264157698805018993750047178397432649669414072290757358175440980787994732098075458647580233894834844941938400969173142339584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284034392668018143405795137234757622961434108762843666412285737029630148702277769086174123077981047876593928237167255574065149784293764937588391038868527733487880761253547737088 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogP6) / ((1 : Rat) - (q11EdgeS002G028082P05LogY ^ 2))))) + ((q11EdgeS002G028082P05LogUp - q11EdgeS002G028082P05LogDown) / q11EdgeS002G028082P05LogDown)) + ((q11EdgeS002G028082P05LogK : Rat) * L2.hi))) = N3.frac (928804151710) 1099511627776 := root129_rup_cert (928804151710 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G028082P05LogPositive.lo = N3.frac (232201037927) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G028082P05LogPositive.hi = N3.frac (464402075855) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (928804151708 : Int) * 274877906944 = (232201037927 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogP6) / ((1 : Rat) - (q11EdgeS002G028082P05LogY ^ 2))))) + ((q11EdgeS002G028082P05LogK : Rat) * L2.lo))) = q11EdgeS002G028082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (928804151710 : Int) * 549755813888 = (464402075855 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082P05LogY * q11EdgeS002G028082P05LogP6) / ((1 : Rat) - (q11EdgeS002G028082P05LogY ^ 2))))) + ((q11EdgeS002G028082P05LogUp - q11EdgeS002G028082P05LogDown) / q11EdgeS002G028082P05LogDown)) + ((q11EdgeS002G028082P05LogK : Rat) * L2.hi))) = q11EdgeS002G028082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G028082P05LogValue : QI := ⟨((232201037927 : Rat) / 274877906944), ((464402075855 : Rat) / 549755813888)⟩
theorem q11EdgeS002G028082P05LogValue_exact : logI q11EdgeS002G028082P05LogArgument = q11EdgeS002G028082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G028082P05LogArgument q11EdgeS002G028082P05LogK q11EdgeS002G028082P05LogPositive q11EdgeS002G028082P05LogValue q11EdgeS002G028082P05LogK_exact q11EdgeS002G028082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P05LogArgument = N3.frac (3600885079398337386378420343777006182809) (1547185100461996014603835514158506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1547185100461996014603835514158506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1547185100461996014603835514158506249999 rfl
  have hInt7 : (0 : Int) * 1547185100461996014603835514158506250000 < (3600885079398337386378420343777006182809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3600885079398337386378420343777006182808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G028082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082P05LogPositive.lo = N3.frac (232201037927) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G028082P05LogPositive.hi = N3.frac (464402075855) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G028082P05LogValue.lo = N3.frac (232201037927) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G028082P05LogValue.hi = N3.frac (464402075855) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (232201037927 : Int) * 274877906944 = (232201037927 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G028082P05LogPositive.lo = q11EdgeS002G028082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (464402075855 : Int) * 549755813888 = (464402075855 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G028082P05LogPositive.hi = q11EdgeS002G028082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G028082P05AtanMagnitude : Rat := ((59541689933925530053 : Rat) / 7461383196875000000)
def q11EdgeS002G028082P05AtanReduced : Rat := ((7461383196875000000 : Rat) / 59541689933925530053)
def q11EdgeS002G028082P05AtanRatio : Rat := ((-29696157146425530053 : Rat) / 245628142932577120212)
def q11EdgeS002G028082P05AtanDown : Rat := ((-66464839275 : Rat) / 549755813888)
def q11EdgeS002G028082P05AtanUp : Rat := ((-132929678549 : Rat) / 1099511627776)
def q11EdgeS002G028082P05AtanIndex : Nat := 1
theorem q11EdgeS002G028082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G028082P05AtanArgument = q11EdgeS002G028082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G028082P05AtanArgument = N3.frac (59541689933925530053) (7461383196875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7461383196875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7461383196874999999 rfl
  have hInt5 : (0 : Int) * 7461383196875000000 ≤ (59541689933925530053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59541689933925530053 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G028082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G028082P05AtanMagnitude = N3.frac (59541689933925530053) (7461383196875000000) := rfl
  have hInt8 : (7461383196875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7461383196875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (59541689933925530053 : Int) * 7461383196875000000 = (59541689933925530053 : Int) * 7461383196875000000 := rfl
  have hBridge11 : q11EdgeS002G028082P05AtanArgument = q11EdgeS002G028082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G028082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G028082P05AtanMagnitude = q11EdgeS002G028082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G028082P05AtanMagnitude = N3.frac (59541689933925530053) (7461383196875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7461383196875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7461383196874999999 rfl
  have hInt5 : (1 : Int) * 7461383196875000000 < (59541689933925530053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52080306737050530052 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G028082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7461383196875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59541689933925530053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (59541689933925530053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7461383196875000000 * (59541689933925530053 : Int) = (7461383196875000000 : Int) * 1 * (59541689933925530053 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G028082P05AtanMagnitude) = N3.frac (7461383196875000000) (59541689933925530053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G028082P05AtanReduced = N3.frac (7461383196875000000) (59541689933925530053) := rfl
  have hInt14 : (59541689933925530053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (59541689933925530053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7461383196875000000 : Int) * 59541689933925530053 = (7461383196875000000 : Int) * 59541689933925530053 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G028082P05AtanMagnitude) = q11EdgeS002G028082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G028082P05AtanIndex_exact : atIdx q11EdgeS002G028082P05AtanReduced = q11EdgeS002G028082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G028082P05AtanReduced = N3.frac (7461383196875000000) (59541689933925530053) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (59541689933925530053 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59541689933925530052 rfl
  have hInt12 : (1 : Int) * 59541689933925530053 ≤ (7461383196875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149375641074469947 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G028082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (59541689933925530053 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59541689933925530052 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (7461383196875000000 : Int) * 8 < (3 : Int) * 59541689933925530053 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118934004226776590158 rfl
  have hBridge25 : q11EdgeS002G028082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G028082P05AtanIndex]
theorem q11EdgeS002G028082P05AtanRatio_exact : (q11EdgeS002G028082P05AtanReduced - (q11EdgeS002G028082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G028082P05AtanReduced * ((q11EdgeS002G028082P05AtanIndex : Rat) / 4)) = q11EdgeS002G028082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G028082P05AtanReduced = N3.frac (7461383196875000000) (59541689933925530053) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G028082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G028082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G028082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G028082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (59541689933925530053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (238166759735702120212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7461383196875000000 : Int) * 4 - (1 : Int) * 59541689933925530053) * (238166759735702120212 : Int) = (-29696157146425530053 : Int) * 59541689933925530053 * 4 := rfl
  have hBridge16 : (q11EdgeS002G028082P05AtanReduced - ((q11EdgeS002G028082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-29696157146425530053) (238166759735702120212) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (59541689933925530053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59541689933925530053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7461383196875000000 : Int) * (1 : Int) * (59541689933925530053 : Int) = (1865345799218750000 : Int) * 59541689933925530053 * 4 := rfl
  have hBridge22 : (q11EdgeS002G028082P05AtanReduced * ((q11EdgeS002G028082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1865345799218750000) (59541689933925530053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (59541689933925530053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59541689933925530053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 59541689933925530053 + (1865345799218750000 : Int) * 1) * (59541689933925530053 : Int) = (61407035733144280053 : Int) * 1 * 59541689933925530053 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G028082P05AtanReduced * ((q11EdgeS002G028082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (61407035733144280053) (59541689933925530053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (238166759735702120212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (59541689933925530053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (245628142932577120212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61407035733144280053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-29696157146425530053 : Int) * 59541689933925530053 * (245628142932577120212 : Int) = (-29696157146425530053 : Int) * 238166759735702120212 * (61407035733144280053 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082P05AtanReduced - ((q11EdgeS002G028082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082P05AtanReduced * ((q11EdgeS002G028082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-29696157146425530053) (245628142932577120212) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G028082P05AtanRatio = N3.frac (-29696157146425530053) (245628142932577120212) := rfl
  have hInt35 : (245628142932577120212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (245628142932577120212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-29696157146425530053 : Int) * 245628142932577120212 = (-29696157146425530053 : Int) * 245628142932577120212 := rfl
  have hBridge38 : ((q11EdgeS002G028082P05AtanReduced - ((q11EdgeS002G028082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082P05AtanReduced * ((q11EdgeS002G028082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G028082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G028082P05AtanDown_exact : rdn q11EdgeS002G028082P05AtanRatio = q11EdgeS002G028082P05AtanDown := by
  have hBridge1 : q11EdgeS002G028082P05AtanRatio = N3.frac (-29696157146425530053) (245628142932577120212) := rfl
  have hInt2 : 0 < (245628142932577120212 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-132929678550 : Int) * 245628142932577120212 ≤ (-29696157146425530053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102701184328230300472 rfl
  have hInt4 : (-29696157146425530053 : Int) * 1099511627776 < ((-132929678550 : Int)+1) * 245628142932577120212 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142926958604346819739 rfl
  have hBridge5 : (rdn q11EdgeS002G028082P05AtanRatio) = N3.frac (-132929678550) 1099511627776 := root129_rdn_cert (-132929678550 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082P05AtanDown = N3.frac (-66464839275) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-132929678550 : Int) * 549755813888 = (-66464839275 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G028082P05AtanRatio) = q11EdgeS002G028082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G028082P05AtanUp_exact : rup q11EdgeS002G028082P05AtanRatio = q11EdgeS002G028082P05AtanUp := by
  have hBridge1 : q11EdgeS002G028082P05AtanRatio = N3.frac (-29696157146425530053) (245628142932577120212) := rfl
  have hInt2 : 0 < (245628142932577120212 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-132929678549 : Int)-1) * 245628142932577120212 < (-29696157146425530053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102701184328230300471 rfl
  have hInt4 : (-29696157146425530053 : Int) * 1099511627776 ≤ (-132929678549 : Int) * 245628142932577120212 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142926958604346819740 rfl
  have hBridge5 : (rup q11EdgeS002G028082P05AtanRatio) = N3.frac (-132929678549) 1099511627776 := root129_rup_cert (-132929678549 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082P05AtanUp = N3.frac (-132929678549) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-132929678549 : Int) * 1099511627776 = (-132929678549 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G028082P05AtanRatio) = q11EdgeS002G028082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G028082P05AtanH0 : Rat := ((193235252104667995584832482695708631865271303941168144172492244613312664533653027493091108368856338584562072442375489873 : Rat) / (77 * 2 ^ 390))
def q11EdgeS002G028082P05AtanH1 : Rat := ((636888651070084939066726625017578136472967475202280539192012417486876216746832775273672941206517 : Rat) / (231 * 2 ^ 312))
def q11EdgeS002G028082P05AtanH2 : Rat := ((2103793655609434123709080355637620255124868009370120179749770125722336293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G028082P05AtanH3 : Rat := ((993496200890494193255666699182846684382892787671 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G028082P05AtanH4 : Rat := ((3284787830201565987711359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G028082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082P05AtanP1 : Rat := ((4417574859851582525625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G028082P05AtanP2 : Rat := ((19514967642392728992854639321699853781640625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G028082P05AtanP3 : Rat := ((86208830447851227635633997282925403541823299124609605693603515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G028082P05AtanP4 : Rat := ((380833962083635227339421307206935569313096164069930307687971047347707933618316650390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G028082P05AtanP5 : Rat := ((1682362536678337782896334600705199527347606720476956922911685946021788937759354116332253467197513580322265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G028082P05AtanP6 : Rat := ((7431962447186360897634068522712816649413080121766676579803655293476947824390090981285320914362277648986439448370993137359619140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G028082P05AtanH6_exact : hsum (-q11EdgeS002G028082P05AtanDown ^ 2) 6 0 = q11EdgeS002G028082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G028082P05AtanDown = N3.frac (-66464839275) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66464839275 : Int) * (-66464839275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4417574859851582525625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P05AtanDown ^ 2) = (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) := pow_two q11EdgeS002G028082P05AtanDown
  have hBridge8 : (q11EdgeS002G028082P05AtanDown ^ 2) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P05AtanDown ^ 2)) = N3.frac (-4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G028082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G028082P05AtanH5_exact : hsum (-q11EdgeS002G028082P05AtanDown ^ 2) 5 1 = q11EdgeS002G028082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G028082P05AtanDown = N3.frac (-66464839275) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66464839275 : Int) * (-66464839275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4417574859851582525625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P05AtanDown ^ 2) = (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) := pow_two q11EdgeS002G028082P05AtanDown
  have hBridge8 : (q11EdgeS002G028082P05AtanDown ^ 2) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P05AtanDown ^ 2)) = N3.frac (-4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4417574859851582525625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P05AtanDown ^ 2)) * q11EdgeS002G028082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082P05AtanDown ^ 2)) * q11EdgeS002G028082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082P05AtanDown ^ 2)) * q11EdgeS002G028082P05AtanH6)) = q11EdgeS002G028082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P05AtanDown ^ 2) 5 0 q11EdgeS002G028082P05AtanH6 q11EdgeS002G028082P05AtanH5 q11EdgeS002G028082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_decbf4ead1c950df : q11EdgeS002G028082P05AtanH4 = N3.frac (3284787830201565987711359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G028082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P05AtanH4_exact : hsum (-q11EdgeS002G028082P05AtanDown ^ 2) 4 2 = q11EdgeS002G028082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G028082P05AtanDown = N3.frac (-66464839275) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66464839275 : Int) * (-66464839275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4417574859851582525625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P05AtanDown ^ 2) = (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) := pow_two q11EdgeS002G028082P05AtanDown
  have hBridge8 : (q11EdgeS002G028082P05AtanDown ^ 2) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P05AtanDown ^ 2)) = N3.frac (-4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P05AtanH4 = N3.frac (3284787830201565987711359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_decbf4ead1c950df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4417574859851582525625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4417574859851582525625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P05AtanDown ^ 2)) * q11EdgeS002G028082P05AtanH5) = N3.frac (-4417574859851582525625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4417574859851582525625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3284787830201565987711359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082P05AtanDown ^ 2)) * q11EdgeS002G028082P05AtanH5)) = N3.frac (3284787830201565987711359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3284787830201565987711359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3284787830201565987711359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082P05AtanDown ^ 2)) * q11EdgeS002G028082P05AtanH5)) = q11EdgeS002G028082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P05AtanDown ^ 2) 4 1 q11EdgeS002G028082P05AtanH5 q11EdgeS002G028082P05AtanH4 q11EdgeS002G028082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0281a9a9eb7f02e8 : q11EdgeS002G028082P05AtanH3 = N3.frac (993496200890494193255666699182846684382892787671) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G028082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P05AtanH3_exact : hsum (-q11EdgeS002G028082P05AtanDown ^ 2) 3 3 = q11EdgeS002G028082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G028082P05AtanDown = N3.frac (-66464839275) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66464839275 : Int) * (-66464839275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4417574859851582525625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P05AtanDown ^ 2) = (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) := pow_two q11EdgeS002G028082P05AtanDown
  have hBridge8 : (q11EdgeS002G028082P05AtanDown ^ 2) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P05AtanDown ^ 2)) = N3.frac (-4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P05AtanH3 = N3.frac (993496200890494193255666699182846684382892787671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0281a9a9eb7f02e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P05AtanH4 = N3.frac (3284787830201565987711359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_decbf4ead1c950df
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4417574859851582525625 : Int) * (3284787830201565987711359 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1612310682071651858480946187085413090080119375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P05AtanDown ^ 2)) * q11EdgeS002G028082P05AtanH4) = N3.frac (-1612310682071651858480946187085413090080119375) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1612310682071651858480946187085413090080119375 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (993496200890494193255666699182846684382892787671 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082P05AtanDown ^ 2)) * q11EdgeS002G028082P05AtanH4)) = N3.frac (993496200890494193255666699182846684382892787671) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (993496200890494193255666699182846684382892787671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (993496200890494193255666699182846684382892787671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082P05AtanDown ^ 2)) * q11EdgeS002G028082P05AtanH4)) = q11EdgeS002G028082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P05AtanDown ^ 2) 3 2 q11EdgeS002G028082P05AtanH4 q11EdgeS002G028082P05AtanH3 q11EdgeS002G028082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bd81123f205918a8 : q11EdgeS002G028082P05AtanH2 = N3.frac (2103793655609434123709080355637620255124868009370120179749770125722336293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G028082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P05AtanH2_exact : hsum (-q11EdgeS002G028082P05AtanDown ^ 2) 2 4 = q11EdgeS002G028082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G028082P05AtanDown = N3.frac (-66464839275) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66464839275 : Int) * (-66464839275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4417574859851582525625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P05AtanDown ^ 2) = (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) := pow_two q11EdgeS002G028082P05AtanDown
  have hBridge8 : (q11EdgeS002G028082P05AtanDown ^ 2) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P05AtanDown ^ 2)) = N3.frac (-4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P05AtanH2 = N3.frac (2103793655609434123709080355637620255124868009370120179749770125722336293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bd81123f205918a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P05AtanH3 = N3.frac (993496200890494193255666699182846684382892787671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0281a9a9eb7f02e8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4417574859851582525625 : Int) * (993496200890494193255666699182846684382892787671 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-4388843840411904564164889988740716846014710811671775848057467041569375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P05AtanDown ^ 2)) * q11EdgeS002G028082P05AtanH3) = N3.frac (-4388843840411904564164889988740716846014710811671775848057467041569375) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-4388843840411904564164889988740716846014710811671775848057467041569375 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2103793655609434123709080355637620255124868009370120179749770125722336293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082P05AtanDown ^ 2)) * q11EdgeS002G028082P05AtanH3)) = N3.frac (2103793655609434123709080355637620255124868009370120179749770125722336293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2103793655609434123709080355637620255124868009370120179749770125722336293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2103793655609434123709080355637620255124868009370120179749770125722336293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082P05AtanDown ^ 2)) * q11EdgeS002G028082P05AtanH3)) = q11EdgeS002G028082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P05AtanDown ^ 2) 2 3 q11EdgeS002G028082P05AtanH3 q11EdgeS002G028082P05AtanH2 q11EdgeS002G028082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2b31cf4f9bbe652b : q11EdgeS002G028082P05AtanH1 = N3.frac (636888651070084939066726625017578136472967475202280539192012417486876216746832775273672941206517) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G028082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P05AtanH1_exact : hsum (-q11EdgeS002G028082P05AtanDown ^ 2) 1 5 = q11EdgeS002G028082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G028082P05AtanDown = N3.frac (-66464839275) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66464839275 : Int) * (-66464839275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4417574859851582525625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P05AtanDown ^ 2) = (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) := pow_two q11EdgeS002G028082P05AtanDown
  have hBridge8 : (q11EdgeS002G028082P05AtanDown ^ 2) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P05AtanDown ^ 2)) = N3.frac (-4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P05AtanH1 = N3.frac (636888651070084939066726625017578136472967475202280539192012417486876216746832775273672941206517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2b31cf4f9bbe652b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P05AtanH2 = N3.frac (2103793655609434123709080355637620255124868009370120179749770125722336293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bd81123f205918a8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4417574859851582525625 : Int) * (2103793655609434123709080355637620255124868009370120179749770125722336293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-1858733192667098884550332513744153499125748137602142256207063705300270049375171720973708001625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P05AtanDown ^ 2)) * q11EdgeS002G028082P05AtanH2) = N3.frac (-1858733192667098884550332513744153499125748137602142256207063705300270049375171720973708001625) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-1858733192667098884550332513744153499125748137602142256207063705300270049375171720973708001625 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (636888651070084939066726625017578136472967475202280539192012417486876216746832775273672941206517 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082P05AtanDown ^ 2)) * q11EdgeS002G028082P05AtanH2)) = N3.frac (636888651070084939066726625017578136472967475202280539192012417486876216746832775273672941206517) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (636888651070084939066726625017578136472967475202280539192012417486876216746832775273672941206517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (636888651070084939066726625017578136472967475202280539192012417486876216746832775273672941206517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082P05AtanDown ^ 2)) * q11EdgeS002G028082P05AtanH2)) = q11EdgeS002G028082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P05AtanDown ^ 2) 1 4 q11EdgeS002G028082P05AtanH2 q11EdgeS002G028082P05AtanH1 q11EdgeS002G028082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d04dc4ad30443bb6 : q11EdgeS002G028082P05AtanH0 = N3.frac (193235252104667995584832482695708631865271303941168144172492244613312664533653027493091108368856338584562072442375489873) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G028082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P05AtanH0_exact : hsum (-q11EdgeS002G028082P05AtanDown ^ 2) 0 6 = q11EdgeS002G028082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G028082P05AtanDown = N3.frac (-66464839275) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66464839275 : Int) * (-66464839275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4417574859851582525625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P05AtanDown ^ 2) = (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) := pow_two q11EdgeS002G028082P05AtanDown
  have hBridge8 : (q11EdgeS002G028082P05AtanDown ^ 2) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P05AtanDown ^ 2)) = N3.frac (-4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P05AtanH0 = N3.frac (193235252104667995584832482695708631865271303941168144172492244613312664533653027493091108368856338584562072442375489873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d04dc4ad30443bb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P05AtanH1 = N3.frac (636888651070084939066726625017578136472967475202280539192012417486876216746832775273672941206517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2b31cf4f9bbe652b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4417574859851582525625 : Int) * (636888651070084939066726625017578136472967475202280539192012417486876216746832775273672941206517 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-937834431163997973278626917799096966161651183685577007156945282810252356285226399958395735216525693332990293856499375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P05AtanDown ^ 2)) * q11EdgeS002G028082P05AtanH1) = N3.frac (-937834431163997973278626917799096966161651183685577007156945282810252356285226399958395735216525693332990293856499375) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-937834431163997973278626917799096966161651183685577007156945282810252356285226399958395735216525693332990293856499375 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193235252104667995584832482695708631865271303941168144172492244613312664533653027493091108368856338584562072442375489873 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082P05AtanDown ^ 2)) * q11EdgeS002G028082P05AtanH1)) = N3.frac (193235252104667995584832482695708631865271303941168144172492244613312664533653027493091108368856338584562072442375489873) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193235252104667995584832482695708631865271303941168144172492244613312664533653027493091108368856338584562072442375489873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193235252104667995584832482695708631865271303941168144172492244613312664533653027493091108368856338584562072442375489873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082P05AtanDown ^ 2)) * q11EdgeS002G028082P05AtanH1)) = q11EdgeS002G028082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P05AtanDown ^ 2) 0 5 q11EdgeS002G028082P05AtanH1 q11EdgeS002G028082P05AtanH0 q11EdgeS002G028082P05AtanH1_exact hBridge33
theorem q11EdgeS002G028082P05AtanP0_exact : (q11EdgeS002G028082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G028082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G028082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_816b118470aa1171 : q11EdgeS002G028082P05AtanP1 = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G028082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P05AtanP1_exact : (q11EdgeS002G028082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G028082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G028082P05AtanP1 = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_816b118470aa1171
  have hBridge2 : q11EdgeS002G028082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082P05AtanDown = N3.frac (-66464839275) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66464839275 : Int) * (-66464839275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4417574859851582525625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P05AtanDown ^ 2) = (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) := pow_two q11EdgeS002G028082P05AtanDown
  have hBridge10 : (q11EdgeS002G028082P05AtanDown ^ 2) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4417574859851582525625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4417574859851582525625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P05AtanP0 * (q11EdgeS002G028082P05AtanDown ^ 2)) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4417574859851582525625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4417574859851582525625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P05AtanP0 * (q11EdgeS002G028082P05AtanDown ^ 2)) = q11EdgeS002G028082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P05AtanDown ^ 2) 0 q11EdgeS002G028082P05AtanP0 q11EdgeS002G028082P05AtanP1 q11EdgeS002G028082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8bed8d7dfc638003 : q11EdgeS002G028082P05AtanP2 = N3.frac (19514967642392728992854639321699853781640625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G028082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P05AtanP2_exact : (q11EdgeS002G028082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G028082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G028082P05AtanP2 = N3.frac (19514967642392728992854639321699853781640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8bed8d7dfc638003
  have hBridge2 : q11EdgeS002G028082P05AtanP1 = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_816b118470aa1171
  have hBridge3 : q11EdgeS002G028082P05AtanDown = N3.frac (-66464839275) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66464839275 : Int) * (-66464839275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4417574859851582525625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P05AtanDown ^ 2) = (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) := pow_two q11EdgeS002G028082P05AtanDown
  have hBridge10 : (q11EdgeS002G028082P05AtanDown ^ 2) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4417574859851582525625 : Int) * (4417574859851582525625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (19514967642392728992854639321699853781640625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P05AtanP1 * (q11EdgeS002G028082P05AtanDown ^ 2)) = N3.frac (19514967642392728992854639321699853781640625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19514967642392728992854639321699853781640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (19514967642392728992854639321699853781640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P05AtanP1 * (q11EdgeS002G028082P05AtanDown ^ 2)) = q11EdgeS002G028082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P05AtanDown ^ 2) 1 q11EdgeS002G028082P05AtanP1 q11EdgeS002G028082P05AtanP2 q11EdgeS002G028082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c95b1f5d5bea1c19 : q11EdgeS002G028082P05AtanP3 = N3.frac (86208830447851227635633997282925403541823299124609605693603515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G028082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P05AtanP3_exact : (q11EdgeS002G028082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G028082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G028082P05AtanP3 = N3.frac (86208830447851227635633997282925403541823299124609605693603515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c95b1f5d5bea1c19
  have hBridge2 : q11EdgeS002G028082P05AtanP2 = N3.frac (19514967642392728992854639321699853781640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8bed8d7dfc638003
  have hBridge3 : q11EdgeS002G028082P05AtanDown = N3.frac (-66464839275) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66464839275 : Int) * (-66464839275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4417574859851582525625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P05AtanDown ^ 2) = (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) := pow_two q11EdgeS002G028082P05AtanDown
  have hBridge10 : (q11EdgeS002G028082P05AtanDown ^ 2) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19514967642392728992854639321699853781640625 : Int) * (4417574859851582525625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (86208830447851227635633997282925403541823299124609605693603515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P05AtanP2 * (q11EdgeS002G028082P05AtanDown ^ 2)) = N3.frac (86208830447851227635633997282925403541823299124609605693603515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86208830447851227635633997282925403541823299124609605693603515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (86208830447851227635633997282925403541823299124609605693603515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P05AtanP2 * (q11EdgeS002G028082P05AtanDown ^ 2)) = q11EdgeS002G028082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P05AtanDown ^ 2) 2 q11EdgeS002G028082P05AtanP2 q11EdgeS002G028082P05AtanP3 q11EdgeS002G028082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6ba2b635ae1772c1 : q11EdgeS002G028082P05AtanP4 = N3.frac (380833962083635227339421307206935569313096164069930307687971047347707933618316650390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G028082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P05AtanP4_exact : (q11EdgeS002G028082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G028082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G028082P05AtanP4 = N3.frac (380833962083635227339421307206935569313096164069930307687971047347707933618316650390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6ba2b635ae1772c1
  have hBridge2 : q11EdgeS002G028082P05AtanP3 = N3.frac (86208830447851227635633997282925403541823299124609605693603515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c95b1f5d5bea1c19
  have hBridge3 : q11EdgeS002G028082P05AtanDown = N3.frac (-66464839275) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66464839275 : Int) * (-66464839275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4417574859851582525625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P05AtanDown ^ 2) = (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) := pow_two q11EdgeS002G028082P05AtanDown
  have hBridge10 : (q11EdgeS002G028082P05AtanDown ^ 2) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86208830447851227635633997282925403541823299124609605693603515625 : Int) * (4417574859851582525625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (380833962083635227339421307206935569313096164069930307687971047347707933618316650390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P05AtanP3 * (q11EdgeS002G028082P05AtanDown ^ 2)) = N3.frac (380833962083635227339421307206935569313096164069930307687971047347707933618316650390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (380833962083635227339421307206935569313096164069930307687971047347707933618316650390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (380833962083635227339421307206935569313096164069930307687971047347707933618316650390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P05AtanP3 * (q11EdgeS002G028082P05AtanDown ^ 2)) = q11EdgeS002G028082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P05AtanDown ^ 2) 3 q11EdgeS002G028082P05AtanP3 q11EdgeS002G028082P05AtanP4 q11EdgeS002G028082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a4473e3471c1b6ce : q11EdgeS002G028082P05AtanP5 = N3.frac (1682362536678337782896334600705199527347606720476956922911685946021788937759354116332253467197513580322265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G028082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P05AtanP5_exact : (q11EdgeS002G028082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G028082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G028082P05AtanP5 = N3.frac (1682362536678337782896334600705199527347606720476956922911685946021788937759354116332253467197513580322265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a4473e3471c1b6ce
  have hBridge2 : q11EdgeS002G028082P05AtanP4 = N3.frac (380833962083635227339421307206935569313096164069930307687971047347707933618316650390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6ba2b635ae1772c1
  have hBridge3 : q11EdgeS002G028082P05AtanDown = N3.frac (-66464839275) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66464839275 : Int) * (-66464839275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4417574859851582525625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P05AtanDown ^ 2) = (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) := pow_two q11EdgeS002G028082P05AtanDown
  have hBridge10 : (q11EdgeS002G028082P05AtanDown ^ 2) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (380833962083635227339421307206935569313096164069930307687971047347707933618316650390625 : Int) * (4417574859851582525625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1682362536678337782896334600705199527347606720476956922911685946021788937759354116332253467197513580322265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P05AtanP4 * (q11EdgeS002G028082P05AtanDown ^ 2)) = N3.frac (1682362536678337782896334600705199527347606720476956922911685946021788937759354116332253467197513580322265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1682362536678337782896334600705199527347606720476956922911685946021788937759354116332253467197513580322265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1682362536678337782896334600705199527347606720476956922911685946021788937759354116332253467197513580322265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P05AtanP4 * (q11EdgeS002G028082P05AtanDown ^ 2)) = q11EdgeS002G028082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P05AtanDown ^ 2) 4 q11EdgeS002G028082P05AtanP4 q11EdgeS002G028082P05AtanP5 q11EdgeS002G028082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_534cd5254d03df2d : q11EdgeS002G028082P05AtanP6 = N3.frac (7431962447186360897634068522712816649413080121766676579803655293476947824390090981285320914362277648986439448370993137359619140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G028082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P05AtanP6_exact : (q11EdgeS002G028082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G028082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G028082P05AtanP6 = N3.frac (7431962447186360897634068522712816649413080121766676579803655293476947824390090981285320914362277648986439448370993137359619140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_534cd5254d03df2d
  have hBridge2 : q11EdgeS002G028082P05AtanP5 = N3.frac (1682362536678337782896334600705199527347606720476956922911685946021788937759354116332253467197513580322265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a4473e3471c1b6ce
  have hBridge3 : q11EdgeS002G028082P05AtanDown = N3.frac (-66464839275) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66464839275 : Int) * (-66464839275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4417574859851582525625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P05AtanDown ^ 2) = (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanDown) := pow_two q11EdgeS002G028082P05AtanDown
  have hBridge10 : (q11EdgeS002G028082P05AtanDown ^ 2) = N3.frac (4417574859851582525625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1682362536678337782896334600705199527347606720476956922911685946021788937759354116332253467197513580322265625 : Int) * (4417574859851582525625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7431962447186360897634068522712816649413080121766676579803655293476947824390090981285320914362277648986439448370993137359619140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P05AtanP5 * (q11EdgeS002G028082P05AtanDown ^ 2)) = N3.frac (7431962447186360897634068522712816649413080121766676579803655293476947824390090981285320914362277648986439448370993137359619140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7431962447186360897634068522712816649413080121766676579803655293476947824390090981285320914362277648986439448370993137359619140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (7431962447186360897634068522712816649413080121766676579803655293476947824390090981285320914362277648986439448370993137359619140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P05AtanP5 * (q11EdgeS002G028082P05AtanDown ^ 2)) = q11EdgeS002G028082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P05AtanDown ^ 2) 5 q11EdgeS002G028082P05AtanP5 q11EdgeS002G028082P05AtanP6 q11EdgeS002G028082P05AtanP5_exact hBridge19
def q11EdgeS002G028082P05AtanSeries : QI := ⟨((-50461636527909321765299389621096804634734008149339267502327684494118923029708734707427507631067682113700064317427071334106039037823241397415645246355903775 : Rat) / (1001 * 2 ^ 507)), ((-50461636527451797386204099098951905894075959658890547582114048233778028508565846640197914221888456811376407764742417033170268401050130788263007908270992097 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS002G028082P05AtanShifted : QI := ⟨((24931715728463919838682979100816346144781938428153725603395164621821328844978581888875620292400209340892080811307614514415893805859214941346019078924188209081482222024533 : Rat) / (477313995361328125 * 2 ^ 507)), ((24931715728682084463819410082338874064408245166720588266933174305664801388617153809295521315936272337308088717965654178031420126746257293406897506133247965018235378288811 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G028082P05AtanPositive : QI := ⟨((289214510650176652108079578468352836777191049727104370471779151088657805411848092129948808486850828241667020141597240440162878043009223601329210512239893095955681176237909 : Rat) / (477313995361328125 * 2 ^ 507)), ((289214510650394816734215967945512583328373509690318580166374551729559721514529869207675908585765638561519964499188577851980320126473074922835958835018542475441745201678507 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G028082P05AtanValue : QI := ⟨((795019790243 : Rat) / 549755813888), ((198754947561 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_893f988dfc462d2d : q11EdgeS002G028082P05AtanSeries.lo = N3.frac (-50461636527909321765299389621096804634734008149339267502327684494118923029708734707427507631067682113700064317427071334106039037823241397415645246355903775) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c4b872009b0561c : q11EdgeS002G028082P05AtanSeries.hi = N3.frac (-50461636527451797386204099098951905894075959658890547582114048233778028508565846640197914221888456811376407764742417033170268401050130788263007908270992097) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P05AtanSeries_exact : atser q11EdgeS002G028082P05AtanRatio = q11EdgeS002G028082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G028082P05AtanRatio q11EdgeS002G028082P05AtanDown q11EdgeS002G028082P05AtanUp q11EdgeS002G028082P05AtanH0 q11EdgeS002G028082P05AtanP6 q11EdgeS002G028082P05AtanSeries
    q11EdgeS002G028082P05AtanDown_exact q11EdgeS002G028082P05AtanUp_exact q11EdgeS002G028082P05AtanH0_exact q11EdgeS002G028082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P05AtanDown = N3.frac (-66464839275) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G028082P05AtanUp = N3.frac (-132929678549) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G028082P05AtanH0 = N3.frac (193235252104667995584832482695708631865271303941168144172492244613312664533653027493091108368856338584562072442375489873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d04dc4ad30443bb6
  have hBridge7 : q11EdgeS002G028082P05AtanP6 = N3.frac (7431962447186360897634068522712816649413080121766676579803655293476947824390090981285320914362277648986439448370993137359619140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_534cd5254d03df2d
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-66464839275 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66464839274 rfl
  have hBridge11 : q11EdgeS002G028082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-66464839275 : Int) * (193235252104667995584832482695708631865271303941168144172492244613312664533653027493091108368856338584562072442375489873 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (-12843349973400863803782300590169492949155400670719414758174724914407810773551241300945456690667643959587899141143393633608335162075 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanH0) = N3.frac (-12843349973400863803782300590169492949155400670719414758174724914407810773551241300945456690667643959587899141143393633608335162075) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G028082P05AtanDown) = N3.frac (66464839275) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-66464839275) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (66464839275 : Int) * (7431962447186360897634068522712816649413080121766676579803655293476947824390090981285320914362277648986439448370993137359619140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (493964189550077153033393092126444045585784393375919587927556660138448293065648321973755887489884823062808564590497719446735084056854248046875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G028082P05AtanDown) * q11EdgeS002G028082P05AtanP6) = N3.frac (493964189550077153033393092126444045585784393375919587927556660138448293065648321973755887489884823062808564590497719446735084056854248046875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (493964189550077153033393092126444045585784393375919587927556660138448293065648321973755887489884823062808564590497719446735084056854248046875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (493964189550077153033393092126444045585784393375919587927556660138448293065648321973755887489884823062808564590497719446735084056854248046875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G028082P05AtanDown) * q11EdgeS002G028082P05AtanP6) / (13 : Rat)) = N3.frac (493964189550077153033393092126444045585784393375919587927556660138448293065648321973755887489884823062808564590497719446735084056854248046875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-12843349973400863803782300590169492949155400670719414758174724914407810773551241300945456690667643959587899141143393633608335162075 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (493964189550077153033393092126444045585784393375919587927556660138448293065648321973755887489884823062808564590497719446735084056854248046875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-50461636527909321765299389621096804634734008149339267502327684494118923029708734707427507631067682113700064317427071334106039037823241397415645246355903775 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanH0) - (((-q11EdgeS002G028082P05AtanDown) * q11EdgeS002G028082P05AtanP6) / (13 : Rat))) = N3.frac (-50461636527909321765299389621096804634734008149339267502327684494118923029708734707427507631067682113700064317427071334106039037823241397415645246355903775) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-12843349973400863803782300590169492949155400670719414758174724914407810773551241300945456690667643959587899141143393633608335162075 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (493964189550077153033393092126444045585784393375919587927556660138448293065648321973755887489884823062808564590497719446735084056854248046875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-50461636527833251280108677739529662098546535766319056705747792877578079304047413670295397789483723707026622054675398815159102389028444194470889692156685025 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanH0) + (((-q11EdgeS002G028082P05AtanDown) * q11EdgeS002G028082P05AtanP6) / (13 : Rat))) = N3.frac (-50461636527833251280108677739529662098546535766319056705747792877578079304047413670295397789483723707026622054675398815159102389028444194470889692156685025) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-132929678549 : Int) * 549755813888 - (-66464839275 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G028082P05AtanUp - q11EdgeS002G028082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-50461636527833251280108677739529662098546535766319056705747792877578079304047413670295397789483723707026622054675398815159102389028444194470889692156685025 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-50461636527451797386204099098951905894075959658890547582114048233778028508565846640197914221888456811376407764742417033170268401050130788263007908270992097 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanH0) + (((-q11EdgeS002G028082P05AtanDown) * q11EdgeS002G028082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G028082P05AtanUp - q11EdgeS002G028082P05AtanDown)) = N3.frac (-50461636527451797386204099098951905894075959658890547582114048233778028508565846640197914221888456811376407764742417033170268401050130788263007908270992097) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G028082P05AtanSeries.lo = N3.frac (-50461636527909321765299389621096804634734008149339267502327684494118923029708734707427507631067682113700064317427071334106039037823241397415645246355903775) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_893f988dfc462d2d
  have hBridge53 : q11EdgeS002G028082P05AtanSeries.hi = N3.frac (-50461636527451797386204099098951905894075959658890547582114048233778028508565846640197914221888456811376407764742417033170268401050130788263007908270992097) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c4b872009b0561c
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-50461636527909321765299389621096804634734008149339267502327684494118923029708734707427507631067682113700064317427071334106039037823241397415645246355903775 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-50461636527909321765299389621096804634734008149339267502327684494118923029708734707427507631067682113700064317427071334106039037823241397415645246355903775 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanH0) - (((-q11EdgeS002G028082P05AtanDown) * q11EdgeS002G028082P05AtanP6) / (13 : Rat))) = q11EdgeS002G028082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-50461636527451797386204099098951905894075959658890547582114048233778028508565846640197914221888456811376407764742417033170268401050130788263007908270992097 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-50461636527451797386204099098951905894075959658890547582114048233778028508565846640197914221888456811376407764742417033170268401050130788263007908270992097 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G028082P05AtanDown * q11EdgeS002G028082P05AtanH0) + (((-q11EdgeS002G028082P05AtanDown) * q11EdgeS002G028082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G028082P05AtanUp - q11EdgeS002G028082P05AtanDown)) = q11EdgeS002G028082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c3419f0267635ca9 : q11EdgeS002G028082P05AtanShifted.lo = N3.frac (24931715728463919838682979100816346144781938428153725603395164621821328844978581888875620292400209340892080811307614514415893805859214941346019078924188209081482222024533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_959b4c14b10d5da6 : q11EdgeS002G028082P05AtanShifted.hi = N3.frac (24931715728682084463819410082338874064408245166720588266933174305664801388617153809295521315936272337308088717965654178031420126746257293406897506133247965018235378288811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P05AtanShifted_exact : atanS q11EdgeS002G028082P05AtanReduced = q11EdgeS002G028082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G028082P05AtanReduced q11EdgeS002G028082P05AtanRatio q11EdgeS002G028082P05AtanIndex q11EdgeS002G028082P05AtanSeries q11EdgeS002G028082P05AtanShifted
    q11EdgeS002G028082P05AtanIndex_exact q11EdgeS002G028082P05AtanRatio_exact q11EdgeS002G028082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G028082P05AtanSeries.lo = N3.frac (-50461636527909321765299389621096804634734008149339267502327684494118923029708734707427507631067682113700064317427071334106039037823241397415645246355903775) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_893f988dfc462d2d
  have hBridge9 : q11EdgeS002G028082P05AtanSeries.hi = N3.frac (-50461636527451797386204099098951905894075959658890547582114048233778028508565846640197914221888456811376407764742417033170268401050130788263007908270992097) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c4b872009b0561c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-50461636527909321765299389621096804634734008149339267502327684494118923029708734707427507631067682113700064317427071334106039037823241397415645246355903775 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (24931715728463919838682979100816346144781938428153725603395164621821328844978581888875620292400209340892080811307614514415893805859214941346019078924188209081482222024533 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G028082P05AtanSeries.lo) = N3.frac (24931715728463919838682979100816346144781938428153725603395164621821328844978581888875620292400209340892080811307614514415893805859214941346019078924188209081482222024533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-50461636527451797386204099098951905894075959658890547582114048233778028508565846640197914221888456811376407764742417033170268401050130788263007908270992097 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (24931715728682084463819410082338874064408245166720588266933174305664801388617153809295521315936272337308088717965654178031420126746257293406897506133247965018235378288811 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G028082P05AtanSeries.hi) = N3.frac (24931715728682084463819410082338874064408245166720588266933174305664801388617153809295521315936272337308088717965654178031420126746257293406897506133247965018235378288811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G028082P05AtanShifted.lo = N3.frac (24931715728463919838682979100816346144781938428153725603395164621821328844978581888875620292400209340892080811307614514415893805859214941346019078924188209081482222024533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3419f0267635ca9
  have hBridge21 : q11EdgeS002G028082P05AtanShifted.hi = N3.frac (24931715728682084463819410082338874064408245166720588266933174305664801388617153809295521315936272337308088717965654178031420126746257293406897506133247965018235378288811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_959b4c14b10d5da6
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (24931715728463919838682979100816346144781938428153725603395164621821328844978581888875620292400209340892080811307614514415893805859214941346019078924188209081482222024533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (24931715728463919838682979100816346144781938428153725603395164621821328844978581888875620292400209340892080811307614514415893805859214941346019078924188209081482222024533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G028082P05AtanSeries.lo) = q11EdgeS002G028082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (24931715728682084463819410082338874064408245166720588266933174305664801388617153809295521315936272337308088717965654178031420126746257293406897506133247965018235378288811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (24931715728682084463819410082338874064408245166720588266933174305664801388617153809295521315936272337308088717965654178031420126746257293406897506133247965018235378288811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G028082P05AtanSeries.hi) = q11EdgeS002G028082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G028082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2c8cac7d9d32b7d2 : q11EdgeS002G028082P05AtanPositive.lo = N3.frac (289214510650176652108079578468352836777191049727104370471779151088657805411848092129948808486850828241667020141597240440162878043009223601329210512239893095955681176237909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82e87a62f4abc2ce : q11EdgeS002G028082P05AtanPositive.hi = N3.frac (289214510650394816734215967945512583328373509690318580166374551729559721514529869207675908585765638561519964499188577851980320126473074922835958835018542475441745201678507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P05AtanPositive_exact : atanP q11EdgeS002G028082P05AtanMagnitude = q11EdgeS002G028082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G028082P05AtanMagnitude q11EdgeS002G028082P05AtanReduced q11EdgeS002G028082P05AtanShifted q11EdgeS002G028082P05AtanPositive
    q11EdgeS002G028082P05AtanReduced_exact q11EdgeS002G028082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P05AtanMagnitude = N3.frac (59541689933925530053) (7461383196875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7461383196875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7461383196874999999 rfl
  have hInt7 : (1 : Int) * 7461383196875000000 < (59541689933925530053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52080306737050530052 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G028082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G028082P05AtanShifted.lo = N3.frac (24931715728463919838682979100816346144781938428153725603395164621821328844978581888875620292400209340892080811307614514415893805859214941346019078924188209081482222024533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3419f0267635ca9
  have hBridge24 : q11EdgeS002G028082P05AtanShifted.hi = N3.frac (24931715728682084463819410082338874064408245166720588266933174305664801388617153809295521315936272337308088717965654178031420126746257293406897506133247965018235378288811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_959b4c14b10d5da6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (24931715728682084463819410082338874064408245166720588266933174305664801388617153809295521315936272337308088717965654178031420126746257293406897506133247965018235378288811 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (289214510650176652108079578468352836777191049727104370471779151088657805411848092129948808486850828241667020141597240440162878043009223601329210512239893095955681176237909 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082P05AtanShifted.hi) = N3.frac (289214510650176652108079578468352836777191049727104370471779151088657805411848092129948808486850828241667020141597240440162878043009223601329210512239893095955681176237909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (24931715728463919838682979100816346144781938428153725603395164621821328844978581888875620292400209340892080811307614514415893805859214941346019078924188209081482222024533 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (289214510650394816734215967945512583328373509690318580166374551729559721514529869207675908585765638561519964499188577851980320126473074922835958835018542475441745201678507 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082P05AtanShifted.lo) = N3.frac (289214510650394816734215967945512583328373509690318580166374551729559721514529869207675908585765638561519964499188577851980320126473074922835958835018542475441745201678507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G028082P05AtanPositive.lo = N3.frac (289214510650176652108079578468352836777191049727104370471779151088657805411848092129948808486850828241667020141597240440162878043009223601329210512239893095955681176237909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c8cac7d9d32b7d2
  have hBridge46 : q11EdgeS002G028082P05AtanPositive.hi = N3.frac (289214510650394816734215967945512583328373509690318580166374551729559721514529869207675908585765638561519964499188577851980320126473074922835958835018542475441745201678507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82e87a62f4abc2ce
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (289214510650176652108079578468352836777191049727104370471779151088657805411848092129948808486850828241667020141597240440162878043009223601329210512239893095955681176237909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (289214510650176652108079578468352836777191049727104370471779151088657805411848092129948808486850828241667020141597240440162878043009223601329210512239893095955681176237909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082P05AtanShifted.hi) = q11EdgeS002G028082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (289214510650394816734215967945512583328373509690318580166374551729559721514529869207675908585765638561519964499188577851980320126473074922835958835018542475441745201678507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (289214510650394816734215967945512583328373509690318580166374551729559721514529869207675908585765638561519964499188577851980320126473074922835958835018542475441745201678507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082P05AtanShifted.lo) = q11EdgeS002G028082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G028082P05AtanValue_exact : atanI q11EdgeS002G028082P05AtanArgument = q11EdgeS002G028082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G028082P05AtanArgument q11EdgeS002G028082P05AtanMagnitude q11EdgeS002G028082P05AtanPositive q11EdgeS002G028082P05AtanValue
    q11EdgeS002G028082P05AtanMagnitude_exact q11EdgeS002G028082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P05AtanArgument = N3.frac (59541689933925530053) (7461383196875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7461383196875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7461383196874999999 rfl
  have hInt7 : (0 : Int) * 7461383196875000000 ≤ (59541689933925530053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59541689933925530053 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G028082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082P05AtanPositive.lo = N3.frac (289214510650176652108079578468352836777191049727104370471779151088657805411848092129948808486850828241667020141597240440162878043009223601329210512239893095955681176237909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c8cac7d9d32b7d2
  have hBridge10 : q11EdgeS002G028082P05AtanPositive.hi = N3.frac (289214510650394816734215967945512583328373509690318580166374551729559721514529869207675908585765638561519964499188577851980320126473074922835958835018542475441745201678507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82e87a62f4abc2ce
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1590039580486 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (289214510650176652108079578468352836777191049727104370471779151088657805411848092129948808486850828241667020141597240440162878043009223601329210512239893095955681176237909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 132064027822864269041790755326262844207159523436303509555495070846860710667671315124542708188577233834937418898548636276657769774452975666679396680151172440225656428560384 rfl
  have hInt13 : (289214510650176652108079578468352836777191049727104370471779151088657805411848092129948808486850828241667020141597240440162878043009223601329210512239893095955681176237909 : Int) * 1099511627776 < ((1590039580486 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 67927671304579457269439889603206562004318667975385202253145960614579104408078149562844581998082315805445733616813157612516209339464949043182777155112827559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS002G028082P05AtanPositive.lo) = N3.frac (1590039580486) 1099511627776 := root129_rdn_cert (1590039580486 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1590039580488 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (289214510650394816734215967945512583328373509690318580166374551729559721514529869207675908585765638561519964499188577851980320126473074922835958835018542475441745201678507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 171946871901784610549990614071022089729286114302603586147793458202447569256010154503069123937711743756160286647429446125427809624468616303927861422381771359772639003410431 rfl
  have hInt17 : (289214510650394816734215967945512583328373509690318580166374551729559721514529869207675908585765638561519964499188577851980320126473074922835958835018542475441745201678507 : Int) * 1099511627776 ≤ (1590039580488 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28044827225659115761240030858447316482192077109085125660847573258992245819739310184318166248947805884222865867932347763746169489449308405934312412882228640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS002G028082P05AtanPositive.hi) = N3.frac (1590039580488) 1099511627776 := root129_rup_cert (1590039580488 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G028082P05AtanValue.lo = N3.frac (795019790243) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G028082P05AtanValue.hi = N3.frac (198754947561) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1590039580486 : Int) * 549755813888 = (795019790243 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G028082P05AtanPositive.lo) = q11EdgeS002G028082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1590039580488 : Int) * 137438953472 = (198754947561 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G028082P05AtanPositive.hi) = q11EdgeS002G028082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G028082P05 : EV := ⟨⟨((-82471337515 : Rat) / 137438953472), ((-659770700117 : Rat) / 1099511627776)⟩, ⟨((232201037927 : Rat) / 549755813888), ((464402075855 : Rat) / 1099511627776)⟩, ⟨((795019790243 : Rat) / 549755813888), ((198754947561 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G028082P05AtU_exact : edge q11EdgeS002G028082P05U q11EdgeS002G028082Y = q11EdgeS002G028082P05 := by
  refine q11Edge082_exact q11EdgeS002G028082P05U q11EdgeS002G028082Y q11EdgeS002G028082P05LogArgument q11EdgeS002G028082P05AtanArgument q11EdgeS002G028082P05LogValue q11EdgeS002G028082P05AtanValue q11EdgeS002G028082P05
    q11EdgeS002G028082P05LogArgument_exact q11EdgeS002G028082P05AtanArgument_exact q11EdgeS002G028082P05LogValue_exact q11EdgeS002G028082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P05U = N3.frac (59541689933925530053) (39334273864684422500) := rfl
  have hBridge5 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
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
  have hInt17 : 0 < (39334273864684422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39334273864684422499 rfl
  have hInt18 : (0 : Int) * 39334273864684422500 ≤ (59541689933925530053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59541689933925530053 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G028082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15733709545873769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15733709545873768 rfl
  have hInt22 : (0 : Int) * 15733709545873769 ≤ (2984553278750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2984553278750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G028082P05LogValue.lo = N3.frac (232201037927) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G028082P05LogValue.hi = N3.frac (464402075855) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (232201037927 : Int) * (549755813888 : Int) = (232201037927 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P05LogValue.lo) = N3.frac (232201037927) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (464402075855 : Int) * (1099511627776 : Int) = (464402075855 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P05LogValue.hi) = N3.frac (464402075855) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G028082P05AtanValue.lo = N3.frac (795019790243) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G028082P05AtanValue.hi = N3.frac (198754947561) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((232201037927 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-317554775961 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P05LogValue.lo) - (1 : Rat)) = N3.frac (-317554775961) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39334273864684422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21624245742173071871762759680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (59541689933925530053 : Int) * (-317554775961 : Int) * (21624245742173071871762759680000 : Int) = (-18907748007307050589238587455933 : Int) * 39334273864684422500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P05LogValue.lo) - (1 : Rat))) = N3.frac (-18907748007307050589238587455933) (21624245742173071871762759680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (540606143554326796794068992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2984553278750000 : Int) * (795019790243 : Int) * (540606143554326796794068992 : Int) = (148298682602555181827265625 : Int) * 15733709545873769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G028082Y * q11EdgeS002G028082P05AtanValue.lo) = N3.frac (148298682602555181827265625) (540606143554326796794068992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21624245742173071871762759680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (540606143554326796794068992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21624245742173071871762759680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-18907748007307050589238587455933 : Int) * 540606143554326796794068992 + (148298682602555181827265625 : Int) * 21624245742173071871762759680000) * (21624245742173071871762759680000 : Int) = (-12975800703204843316147962455933 : Int) * 21624245742173071871762759680000 * 540606143554326796794068992 := rfl
  have hBridge57 : ((q11EdgeS002G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P05AtanValue.lo)) = N3.frac (-12975800703204843316147962455933) (21624245742173071871762759680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((464402075855 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-635109551921 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P05LogValue.hi) - (1 : Rat)) = N3.frac (-635109551921) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39334273864684422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43248491484346143743525519360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (59541689933925530053 : Int) * (-635109551921 : Int) * (43248491484346143743525519360000 : Int) = (-37815496014554559488543249381813 : Int) * 39334273864684422500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P05LogValue.hi) - (1 : Rat))) = N3.frac (-37815496014554559488543249381813) (43248491484346143743525519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (135151535888581699198517248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2984553278750000 : Int) * (198754947561 : Int) * (135151535888581699198517248 : Int) = (37074670650685429101796875 : Int) * 15733709545873769 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G028082Y * q11EdgeS002G028082P05AtanValue.hi) = N3.frac (37074670650685429101796875) (135151535888581699198517248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43248491484346143743525519360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (135151535888581699198517248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43248491484346143743525519360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-37815496014554559488543249381813 : Int) * 135151535888581699198517248 + (37074670650685429101796875 : Int) * 43248491484346143743525519360000) * (43248491484346143743525519360000 : Int) = (-25951601406335222175968249381813 : Int) * 43248491484346143743525519360000 * 135151535888581699198517248 := rfl
  have hBridge77 : ((q11EdgeS002G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P05AtanValue.hi)) = N3.frac (-25951601406335222175968249381813) (43248491484346143743525519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21624245742173071871762759680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-659770700120 : Int) * 21624245742173071871762759680000 ≤ (-12975800703204843316147962455933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2733904539114826628279662804992 rfl
  have hInt80 : (-12975800703204843316147962455933 : Int) * 1099511627776 < ((-659770700120 : Int)+1) * 21624245742173071871762759680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18890341203058245243483096875007 rfl
  have hBridge81 : (rdn ((q11EdgeS002G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P05AtanValue.lo))) = N3.frac (-659770700120) 1099511627776 := root129_rdn_cert (-659770700120 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43248491484346143743525519360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-659770700117 : Int)-1) * 43248491484346143743525519360000 < (-25951601406335222175968249381813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 845361697834751056445924442111 rfl
  have hInt84 : (-25951601406335222175968249381813 : Int) * 1099511627776 ≤ (-659770700117 : Int) * 43248491484346143743525519360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42403129786511392687079594917888 rfl
  have hBridge85 : (rup ((q11EdgeS002G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P05AtanValue.hi))) = N3.frac (-659770700117) 1099511627776 := root129_rup_cert (-659770700117 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G028082P05.g.lo = N3.frac (-82471337515) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-659770700120 : Int) * 137438953472 = (-82471337515 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P05AtanValue.lo))) = q11EdgeS002G028082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G028082P05.g.hi = N3.frac (-659770700117) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-659770700117 : Int) * 1099511627776 = (-659770700117 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P05AtanValue.hi))) = q11EdgeS002G028082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G028082P05.l.lo = N3.frac (232201037927) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (232201037927 : Int) * 549755813888 = (232201037927 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P05LogValue.lo) = q11EdgeS002G028082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G028082P05.l.hi = N3.frac (464402075855) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (464402075855 : Int) * 1099511627776 = (464402075855 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P05LogValue.hi) = q11EdgeS002G028082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G028082P05.a.lo = N3.frac (795019790243) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (795019790243 : Int) * 549755813888 = (795019790243 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G028082P05AtanValue.lo = q11EdgeS002G028082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G028082P05.a.hi = N3.frac (198754947561) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (198754947561 : Int) * 137438953472 = (198754947561 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G028082P05AtanValue.hi = q11EdgeS002G028082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G028082P05_exact : edge (q11EdgeS002G028082X - pinnedEdge 5) q11EdgeS002G028082Y = q11EdgeS002G028082P05 := by
  rw [q11EdgeS002G028082P05U_exact]
  exact q11EdgeS002G028082P05AtU_exact

end Li2Lean.P0.Q11Data
end
