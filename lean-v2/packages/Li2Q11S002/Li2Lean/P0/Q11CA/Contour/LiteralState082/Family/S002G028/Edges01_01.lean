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
def q11EdgeS002G028082P01U : Rat := ((79208826866267741303 : Rat) / 39334273864684422500)
def q11EdgeS002G028082P01LogArgument : Rat := ((6329710492740986925994245803201332137809 : Rat) / 1547185100461996014603835514158506250000)
def q11EdgeS002G028082P01AtanArgument : Rat := ((79208826866267741303 : Rat) / 7461383196875000000)
theorem q11EdgeS002G028082P01U_exact : q11EdgeS002G028082X - pinnedEdge 1 = q11EdgeS002G028082P01U := by
  have hBridge1 : q11EdgeS002G028082X = N3.frac (187918359131048799481) (78668547729368845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39334273864684422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187918359131048799481 : Int) * 32 - (12 : Int) * 78668547729368845000) * (39334273864684422500 : Int) = (79208826866267741303 : Int) * 78668547729368845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G028082X - pinnedEdge 1) = N3.frac (79208826866267741303) (39334273864684422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G028082P01U = N3.frac (79208826866267741303) (39334273864684422500) := rfl
  have hInt9 : (39334273864684422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39334273864684422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (79208826866267741303 : Int) * 39334273864684422500 = (79208826866267741303 : Int) * 39334273864684422500 := rfl
  have hBridge12 : (q11EdgeS002G028082X - pinnedEdge 1) = q11EdgeS002G028082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G028082P01LogArgument_exact : q11EdgeS002G028082P01U ^ 2 + q11EdgeS002G028082Y ^ 2 = q11EdgeS002G028082P01LogArgument := by
  have hBridge1 : q11EdgeS002G028082P01U = N3.frac (79208826866267741303) (39334273864684422500) := rfl
  have hInt2 : (39334273864684422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39334273864684422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1547185100461996014603835514158506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79208826866267741303 : Int) * (79208826866267741303 : Int) * (1547185100461996014603835514158506250000 : Int) = (6274038253530378330984480178201332137809 : Int) * 39334273864684422500 * 39334273864684422500 := rfl
  have hBridge6 : (q11EdgeS002G028082P01U * q11EdgeS002G028082P01U) = N3.frac (6274038253530378330984480178201332137809) (1547185100461996014603835514158506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P01U ^ 2) = (q11EdgeS002G028082P01U * q11EdgeS002G028082P01U) := pow_two q11EdgeS002G028082P01U
  have hBridge8 : (q11EdgeS002G028082P01U ^ 2) = N3.frac (6274038253530378330984480178201332137809) (1547185100461996014603835514158506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6274038253530378330984480178201332137809 : Int) * 247549616073919362336613682265361 + (8907558273697375201562500000000 : Int) * 1547185100461996014603835514158506250000) * (1547185100461996014603835514158506250000 : Int) = (6329710492740986925994245803201332137809 : Int) * 1547185100461996014603835514158506250000 * 247549616073919362336613682265361 := rfl
  have hBridge21 : ((q11EdgeS002G028082P01U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = N3.frac (6329710492740986925994245803201332137809) (1547185100461996014603835514158506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G028082P01LogArgument = N3.frac (6329710492740986925994245803201332137809) (1547185100461996014603835514158506250000) := rfl
  have hInt23 : (1547185100461996014603835514158506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1547185100461996014603835514158506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6329710492740986925994245803201332137809 : Int) * 1547185100461996014603835514158506250000 = (6329710492740986925994245803201332137809 : Int) * 1547185100461996014603835514158506250000 := rfl
  have hBridge26 : ((q11EdgeS002G028082P01U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = q11EdgeS002G028082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G028082P01AtanArgument_exact : q11EdgeS002G028082P01U / q11EdgeS002G028082Y = q11EdgeS002G028082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G028082P01U = N3.frac (79208826866267741303) (39334273864684422500) := rfl
  have hBridge2 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt3 : (39334273864684422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7461383196875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2984553278750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79208826866267741303 : Int) * 15733709545873769 * (7461383196875000000 : Int) = (79208826866267741303 : Int) * 39334273864684422500 * (2984553278750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G028082P01U / q11EdgeS002G028082Y) = N3.frac (79208826866267741303) (7461383196875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G028082P01AtanArgument = N3.frac (79208826866267741303) (7461383196875000000) := rfl
  have hInt10 : (7461383196875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7461383196875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79208826866267741303 : Int) * 7461383196875000000 = (79208826866267741303 : Int) * 7461383196875000000 := rfl
  have hBridge13 : (q11EdgeS002G028082P01U / q11EdgeS002G028082Y) = q11EdgeS002G028082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G028082P01LogK : Int := 2
def q11EdgeS002G028082P01LogDown : Rat := ((1124556829875 : Rat) / 1099511627776)
def q11EdgeS002G028082P01LogUp : Rat := ((281139207469 : Rat) / 274877906944)
def q11EdgeS002G028082P01LogY : Rat := ((25045202099 : Rat) / 2224068457651)
theorem q11EdgeS002G028082P01LogK_exact : logRed q11EdgeS002G028082P01LogArgument = q11EdgeS002G028082P01LogK := by
  have hBridge1 : q11EdgeS002G028082P01LogArgument = N3.frac (6329710492740986925994245803201332137809) (1547185100461996014603835514158506250000) := rfl
  have hInt2 : (1547185100461996014603835514158506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-96743219875234474932582430135488584911 : Int) * 6329710492740986925994245803201332137809 + (395787532960967491988620011220083861096 : Int) * 1547185100461996014603835514158506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G028082P01LogArgument.num = (6329710492740986925994245803201332137809 : Int) ∧ q11EdgeS002G028082P01LogArgument.den = (1547185100461996014603835514158506250000 : Nat) := N3.canonical hInt2 (-96743219875234474932582430135488584911) (395787532960967491988620011220083861096) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6329710492740986925994245803201332137809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6329710492740986925994245803201332137809 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6329710492740986925994245803201332137809 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1547185100461996014603835514158506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1547185100461996014603835514158506250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1547185100461996014603835514158506250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1547185100461996014603835514158506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6329710492740986925994245803201332137809 : Int) * 1 * (6188740401847984058415342056634025000000 : Int) = (6329710492740986925994245803201332137809 : Int) * 1547185100461996014603835514158506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G028082P01LogArgument / pow2z (2 : Int)) = N3.frac (6329710492740986925994245803201332137809) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6188740401847984058415342056634025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6188740401847984058415342056634024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6329710492740986925994245803201332137809 : Int) * 3 ≤ (4 : Int) * 6188740401847984058415342056634025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5765830129168975455678630816932103586573 rfl
  have hBridge42 : (q11EdgeS002G028082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6188740401847984058415342056634025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6188740401847984058415342056634024999999 rfl
  have hInt45 : (2 : Int) * 6188740401847984058415342056634025000000 ≤ (6329710492740986925994245803201332137809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6611650674526992661152053296335946413427 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G028082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G028082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G028082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6329710492740986925994245803201332137809 : Int) - (Nat.log2 1547185100461996014603835514158506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G028082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G028082P01LogDown_exact : rdn (q11EdgeS002G028082P01LogArgument / pow2z q11EdgeS002G028082P01LogK) = q11EdgeS002G028082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G028082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G028082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P01LogArgument = N3.frac (6329710492740986925994245803201332137809) (1547185100461996014603835514158506250000) := rfl
  have hInt10 : (1547185100461996014603835514158506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6329710492740986925994245803201332137809 : Int) * 1 * (6188740401847984058415342056634025000000 : Int) = (6329710492740986925994245803201332137809 : Int) * 1547185100461996014603835514158506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P01LogArgument / pow2z q11EdgeS002G028082P01LogK) = N3.frac (6329710492740986925994245803201332137809) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6188740401847984058415342056634025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1124556829875 : Int) * 6188740401847984058415342056634025000000 ≤ (6329710492740986925994245803201332137809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2967022561573771015231383632498669182784 rfl
  have hInt18 : (6329710492740986925994245803201332137809 : Int) * 1099511627776 < ((1124556829875 : Int)+1) * 6188740401847984058415342056634025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3221717840274213043183958424135355817215 rfl
  have hBridge19 : (rdn (q11EdgeS002G028082P01LogArgument / pow2z q11EdgeS002G028082P01LogK)) = N3.frac (1124556829875) 1099511627776 := root129_rdn_cert (1124556829875 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082P01LogDown = N3.frac (1124556829875) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1124556829875 : Int) * 1099511627776 = (1124556829875 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G028082P01LogArgument / pow2z q11EdgeS002G028082P01LogK)) = q11EdgeS002G028082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082P01LogUp_exact : rup (q11EdgeS002G028082P01LogArgument / pow2z q11EdgeS002G028082P01LogK) = q11EdgeS002G028082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G028082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G028082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P01LogArgument = N3.frac (6329710492740986925994245803201332137809) (1547185100461996014603835514158506250000) := rfl
  have hInt10 : (1547185100461996014603835514158506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6329710492740986925994245803201332137809 : Int) * 1 * (6188740401847984058415342056634025000000 : Int) = (6329710492740986925994245803201332137809 : Int) * 1547185100461996014603835514158506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P01LogArgument / pow2z q11EdgeS002G028082P01LogK) = N3.frac (6329710492740986925994245803201332137809) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6188740401847984058415342056634025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1124556829876 : Int)-1) * 6188740401847984058415342056634025000000 < (6329710492740986925994245803201332137809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2967022561573771015231383632498669182783 rfl
  have hInt18 : (6329710492740986925994245803201332137809 : Int) * 1099511627776 ≤ (1124556829876 : Int) * 6188740401847984058415342056634025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3221717840274213043183958424135355817216 rfl
  have hBridge19 : (rup (q11EdgeS002G028082P01LogArgument / pow2z q11EdgeS002G028082P01LogK)) = N3.frac (1124556829876) 1099511627776 := root129_rup_cert (1124556829876 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082P01LogUp = N3.frac (281139207469) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1124556829876 : Int) * 274877906944 = (281139207469 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G028082P01LogArgument / pow2z q11EdgeS002G028082P01LogK)) = q11EdgeS002G028082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082P01LogY_exact : logCoordinate q11EdgeS002G028082P01LogDown = q11EdgeS002G028082P01LogY := by
  have hBridge1 : q11EdgeS002G028082P01LogDown = N3.frac (1124556829875) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1124556829875 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (25045202099 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G028082P01LogDown - (1 : Rat)) = N3.frac (25045202099) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1124556829875 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2224068457651 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G028082P01LogDown + (1 : Rat)) = N3.frac (2224068457651) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25045202099 : Int) * 1099511627776 * (2224068457651 : Int) = (25045202099 : Int) * 1099511627776 * (2224068457651 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G028082P01LogDown - (1 : Rat)) / (q11EdgeS002G028082P01LogDown + (1 : Rat))) = N3.frac (25045202099) (2224068457651) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G028082P01LogDown = ((q11EdgeS002G028082P01LogDown - (1 : Rat)) / (q11EdgeS002G028082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G028082P01LogDown = N3.frac (25045202099) (2224068457651) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G028082P01LogY = N3.frac (25045202099) (2224068457651) := rfl
  have hInt23 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25045202099 : Int) * 2224068457651 = (25045202099 : Int) * 2224068457651 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G028082P01LogDown = q11EdgeS002G028082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G028082P01LogH0 : Rat := ((10261317042679921712777491716587768714389057335090996287042673215876220550257989822046593161417308989998354701915996534099906508 : Rat) / 10260883282862362812861233715832913524079948193265110146991030106639650540579582420320378099963539758430626307298960723190888465)
def q11EdgeS002G028082P01LogH1 : Rat := ((691512820943561409719634386289872877603309393025708626104389482865950826149248545611345717946332888643 : Rat) / 2074380617472359197189703032672143123380278926100879203465826833402853539213665468390180810414771511465)
def q11EdgeS002G028082P01LogH2 : Rat := ((83880590586185747174860922268982516328793521842946310168844335267128358741088 : Rat) / 419364963767976077956202180774504268883905220325169071958661664845560922734465)
def q11EdgeS002G028082P01LogH3 : Rat := ((2422538204347149252276994125621778771799403139532639 : Rat) / 16956094880062124278774057582483456829979211392911493)
def q11EdgeS002G028082P01LogH4 : Rat := ((54416930906832695570868020 : Rat) / 489701569927491700063342299)
def q11EdgeS002G028082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082P01LogP1 : Rat := ((627262148179754005801 : Rat) / 4946480504318097980437801)
def q11EdgeS002G028082P01LogP2 : Rat := ((393457802539079671612990943697505941651601 : Rat) / 24467669379599024933295898387422015627675629715601)
def q11EdgeS002G028082P01LogP3 : Rat := ((246801186438748584879157763868567388323507858323821853674937401 : Rat) / 121028849572287468385628334999856931856826903412747206914476670951099833401)
def q11EdgeS002G028082P01LogP4 : Rat := ((154809042378881409682065315052623035252978308629343426735292287538772618747665863201 : Rat) / 598666844869367733676681971911152416559965058037771775892013516133579664996728850906257088142791201)
def q11EdgeS002G028082P01LogP5 : Rat := ((97105852480227728376260990352086084334692990967378984075546234377601094464921052660521306677042226429001 : Rat) / 2961293876727954635746387796777175620225093273669584458006069294845497991509258995763456883106360680643759396045876110589001)
def q11EdgeS002G028082P01LogP6 : Rat := ((60910825627573938400495926341204263911127563470692518605189207754286730037772302901171077516954622680666685157188601268634801 : Rat) / 14647982428791388519185917524869750255563406368503829638684476544463226722901599624576364371960149355133992666352793646462573088793402435409955226801)
theorem q11EdgeS002G028082P01LogH6_exact : hsum (q11EdgeS002G028082P01LogY ^ 2) 6 0 = q11EdgeS002G028082P01LogH6 := by
  have hBridge1 : q11EdgeS002G028082P01LogY = N3.frac (25045202099) (2224068457651) := rfl
  have hInt2 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25045202099 : Int) * (25045202099 : Int) * (4946480504318097980437801 : Int) = (627262148179754005801 : Int) * 2224068457651 * 2224068457651 := rfl
  have hBridge6 : (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) = N3.frac (627262148179754005801) (4946480504318097980437801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P01LogY ^ 2) = (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) := pow_two q11EdgeS002G028082P01LogY
  have hBridge8 : (q11EdgeS002G028082P01LogY ^ 2) = N3.frac (627262148179754005801) (4946480504318097980437801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G028082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G028082P01LogH5_exact : hsum (q11EdgeS002G028082P01LogY ^ 2) 5 1 = q11EdgeS002G028082P01LogH5 := by
  have hBridge1 : q11EdgeS002G028082P01LogY = N3.frac (25045202099) (2224068457651) := rfl
  have hInt2 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25045202099 : Int) * (25045202099 : Int) * (4946480504318097980437801 : Int) = (627262148179754005801 : Int) * 2224068457651 * 2224068457651 := rfl
  have hBridge6 : (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) = N3.frac (627262148179754005801) (4946480504318097980437801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P01LogY ^ 2) = (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) := pow_two q11EdgeS002G028082P01LogY
  have hBridge8 : (q11EdgeS002G028082P01LogY ^ 2) = N3.frac (627262148179754005801) (4946480504318097980437801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (627262148179754005801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4946480504318097980437801 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G028082P01LogY ^ 2) * q11EdgeS002G028082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082P01LogY ^ 2) * q11EdgeS002G028082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082P01LogY ^ 2) * q11EdgeS002G028082P01LogH6)) = q11EdgeS002G028082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P01LogY ^ 2) 5 0 q11EdgeS002G028082P01LogH6 q11EdgeS002G028082P01LogH5 q11EdgeS002G028082P01LogH6_exact hBridge32
theorem q11EdgeS002G028082P01LogH4_exact : hsum (q11EdgeS002G028082P01LogY ^ 2) 4 2 = q11EdgeS002G028082P01LogH4 := by
  have hBridge1 : q11EdgeS002G028082P01LogY = N3.frac (25045202099) (2224068457651) := rfl
  have hInt2 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25045202099 : Int) * (25045202099 : Int) * (4946480504318097980437801 : Int) = (627262148179754005801 : Int) * 2224068457651 * 2224068457651 := rfl
  have hBridge6 : (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) = N3.frac (627262148179754005801) (4946480504318097980437801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P01LogY ^ 2) = (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) := pow_two q11EdgeS002G028082P01LogY
  have hBridge8 : (q11EdgeS002G028082P01LogY ^ 2) = N3.frac (627262148179754005801) (4946480504318097980437801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P01LogH4 = N3.frac (54416930906832695570868020) (489701569927491700063342299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54411285547499077784815811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (627262148179754005801 : Int) * (1 : Int) * (54411285547499077784815811 : Int) = (627262148179754005801 : Int) * 4946480504318097980437801 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G028082P01LogY ^ 2) * q11EdgeS002G028082P01LogH5) = N3.frac (627262148179754005801) (54411285547499077784815811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54411285547499077784815811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (489701569927491700063342299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54411285547499077784815811 + (627262148179754005801 : Int) * 9) * (489701569927491700063342299 : Int) = (54416930906832695570868020 : Int) * 9 * 54411285547499077784815811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082P01LogY ^ 2) * q11EdgeS002G028082P01LogH5)) = N3.frac (54416930906832695570868020) (489701569927491700063342299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (489701569927491700063342299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (489701569927491700063342299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54416930906832695570868020 : Int) * 489701569927491700063342299 = (54416930906832695570868020 : Int) * 489701569927491700063342299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082P01LogY ^ 2) * q11EdgeS002G028082P01LogH5)) = q11EdgeS002G028082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P01LogY ^ 2) 4 1 q11EdgeS002G028082P01LogH5 q11EdgeS002G028082P01LogH4 q11EdgeS002G028082P01LogH5_exact hBridge32
theorem q11EdgeS002G028082P01LogH3_exact : hsum (q11EdgeS002G028082P01LogY ^ 2) 3 3 = q11EdgeS002G028082P01LogH3 := by
  have hBridge1 : q11EdgeS002G028082P01LogY = N3.frac (25045202099) (2224068457651) := rfl
  have hInt2 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25045202099 : Int) * (25045202099 : Int) * (4946480504318097980437801 : Int) = (627262148179754005801 : Int) * 2224068457651 * 2224068457651 := rfl
  have hBridge6 : (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) = N3.frac (627262148179754005801) (4946480504318097980437801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P01LogY ^ 2) = (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) := pow_two q11EdgeS002G028082P01LogY
  have hBridge8 : (q11EdgeS002G028082P01LogY ^ 2) = N3.frac (627262148179754005801) (4946480504318097980437801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P01LogH3 = N3.frac (2422538204347149252276994125621778771799403139532639) (16956094880062124278774057582483456829979211392911493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P01LogH4 = N3.frac (54416930906832695570868020) (489701569927491700063342299) := rfl
  have hInt19 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (489701569927491700063342299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2422299268580303468396293940354779547139887341844499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (627262148179754005801 : Int) * (54416930906832695570868020 : Int) * (2422299268580303468396293940354779547139887341844499 : Int) = (34133680977969125814312180999889237073685384020 : Int) * 4946480504318097980437801 * 489701569927491700063342299 := rfl
  have hBridge23 : ((q11EdgeS002G028082P01LogY ^ 2) * q11EdgeS002G028082P01LogH4) = N3.frac (34133680977969125814312180999889237073685384020) (2422299268580303468396293940354779547139887341844499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2422299268580303468396293940354779547139887341844499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16956094880062124278774057582483456829979211392911493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2422299268580303468396293940354779547139887341844499 + (34133680977969125814312180999889237073685384020 : Int) * 7) * (16956094880062124278774057582483456829979211392911493 : Int) = (2422538204347149252276994125621778771799403139532639 : Int) * 7 * 2422299268580303468396293940354779547139887341844499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082P01LogY ^ 2) * q11EdgeS002G028082P01LogH4)) = N3.frac (2422538204347149252276994125621778771799403139532639) (16956094880062124278774057582483456829979211392911493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16956094880062124278774057582483456829979211392911493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16956094880062124278774057582483456829979211392911493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2422538204347149252276994125621778771799403139532639 : Int) * 16956094880062124278774057582483456829979211392911493 = (2422538204347149252276994125621778771799403139532639 : Int) * 16956094880062124278774057582483456829979211392911493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082P01LogY ^ 2) * q11EdgeS002G028082P01LogH4)) = q11EdgeS002G028082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P01LogY ^ 2) 3 2 q11EdgeS002G028082P01LogH4 q11EdgeS002G028082P01LogH3 q11EdgeS002G028082P01LogH4_exact hBridge32
theorem q11EdgeS002G028082P01LogH2_exact : hsum (q11EdgeS002G028082P01LogY ^ 2) 2 4 = q11EdgeS002G028082P01LogH2 := by
  have hBridge1 : q11EdgeS002G028082P01LogY = N3.frac (25045202099) (2224068457651) := rfl
  have hInt2 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25045202099 : Int) * (25045202099 : Int) * (4946480504318097980437801 : Int) = (627262148179754005801 : Int) * 2224068457651 * 2224068457651 := rfl
  have hBridge6 : (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) = N3.frac (627262148179754005801) (4946480504318097980437801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P01LogY ^ 2) = (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) := pow_two q11EdgeS002G028082P01LogY
  have hBridge8 : (q11EdgeS002G028082P01LogY ^ 2) = N3.frac (627262148179754005801) (4946480504318097980437801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P01LogH2 = N3.frac (83880590586185747174860922268982516328793521842946310168844335267128358741088) (419364963767976077956202180774504268883905220325169071958661664845560922734465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P01LogH3 = N3.frac (2422538204347149252276994125621778771799403139532639) (16956094880062124278774057582483456829979211392911493) := rfl
  have hInt19 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16956094880062124278774057582483456829979211392911493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83872992753595215591240436154900853776781044065033814391732332969112184546893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (627262148179754005801 : Int) * (2422538204347149252276994125621778771799403139532639 : Int) * (83872992753595215591240436154900853776781044065033814391732332969112184546893 : Int) = (1519566518106316724097222816332510402495555582499155422400459603234838839 : Int) * 4946480504318097980437801 * 16956094880062124278774057582483456829979211392911493 := rfl
  have hBridge23 : ((q11EdgeS002G028082P01LogY ^ 2) * q11EdgeS002G028082P01LogH3) = N3.frac (1519566518106316724097222816332510402495555582499155422400459603234838839) (83872992753595215591240436154900853776781044065033814391732332969112184546893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83872992753595215591240436154900853776781044065033814391732332969112184546893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (419364963767976077956202180774504268883905220325169071958661664845560922734465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83872992753595215591240436154900853776781044065033814391732332969112184546893 + (1519566518106316724097222816332510402495555582499155422400459603234838839 : Int) * 5) * (419364963767976077956202180774504268883905220325169071958661664845560922734465 : Int) = (83880590586185747174860922268982516328793521842946310168844335267128358741088 : Int) * 5 * 83872992753595215591240436154900853776781044065033814391732332969112184546893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082P01LogY ^ 2) * q11EdgeS002G028082P01LogH3)) = N3.frac (83880590586185747174860922268982516328793521842946310168844335267128358741088) (419364963767976077956202180774504268883905220325169071958661664845560922734465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (419364963767976077956202180774504268883905220325169071958661664845560922734465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (419364963767976077956202180774504268883905220325169071958661664845560922734465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83880590586185747174860922268982516328793521842946310168844335267128358741088 : Int) * 419364963767976077956202180774504268883905220325169071958661664845560922734465 = (83880590586185747174860922268982516328793521842946310168844335267128358741088 : Int) * 419364963767976077956202180774504268883905220325169071958661664845560922734465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082P01LogY ^ 2) * q11EdgeS002G028082P01LogH3)) = q11EdgeS002G028082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P01LogY ^ 2) 2 3 q11EdgeS002G028082P01LogH3 q11EdgeS002G028082P01LogH2 q11EdgeS002G028082P01LogH3_exact hBridge32
theorem q11EdgeS002G028082P01LogH1_exact : hsum (q11EdgeS002G028082P01LogY ^ 2) 1 5 = q11EdgeS002G028082P01LogH1 := by
  have hBridge1 : q11EdgeS002G028082P01LogY = N3.frac (25045202099) (2224068457651) := rfl
  have hInt2 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25045202099 : Int) * (25045202099 : Int) * (4946480504318097980437801 : Int) = (627262148179754005801 : Int) * 2224068457651 * 2224068457651 := rfl
  have hBridge6 : (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) = N3.frac (627262148179754005801) (4946480504318097980437801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P01LogY ^ 2) = (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) := pow_two q11EdgeS002G028082P01LogY
  have hBridge8 : (q11EdgeS002G028082P01LogY ^ 2) = N3.frac (627262148179754005801) (4946480504318097980437801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P01LogH1 = N3.frac (691512820943561409719634386289872877603309393025708626104389482865950826149248545611345717946332888643) (2074380617472359197189703032672143123380278926100879203465826833402853539213665468390180810414771511465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P01LogH2 = N3.frac (83880590586185747174860922268982516328793521842946310168844335267128358741088) (419364963767976077956202180774504268883905220325169071958661664845560922734465) := rfl
  have hInt19 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (419364963767976077956202180774504268883905220325169071958661664845560922734465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2074380617472359197189703032672143123380278926100879203465826833402853539213665468390180810414771511465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (627262148179754005801 : Int) * (83880590586185747174860922268982516328793521842946310168844335267128358741088 : Int) * (2074380617472359197189703032672143123380278926100879203465826833402853539213665468390180810414771511465 : Int) = (52615119441677323066708732491836476549750992082224949113871731666313078026722814618781141409051488 : Int) * 4946480504318097980437801 * 419364963767976077956202180774504268883905220325169071958661664845560922734465 := rfl
  have hBridge23 : ((q11EdgeS002G028082P01LogY ^ 2) * q11EdgeS002G028082P01LogH2) = N3.frac (52615119441677323066708732491836476549750992082224949113871731666313078026722814618781141409051488) (2074380617472359197189703032672143123380278926100879203465826833402853539213665468390180810414771511465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2074380617472359197189703032672143123380278926100879203465826833402853539213665468390180810414771511465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2074380617472359197189703032672143123380278926100879203465826833402853539213665468390180810414771511465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2074380617472359197189703032672143123380278926100879203465826833402853539213665468390180810414771511465 + (52615119441677323066708732491836476549750992082224949113871731666313078026722814618781141409051488 : Int) * 3) * (2074380617472359197189703032672143123380278926100879203465826833402853539213665468390180810414771511465 : Int) = (691512820943561409719634386289872877603309393025708626104389482865950826149248545611345717946332888643 : Int) * 3 * 2074380617472359197189703032672143123380278926100879203465826833402853539213665468390180810414771511465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082P01LogY ^ 2) * q11EdgeS002G028082P01LogH2)) = N3.frac (691512820943561409719634386289872877603309393025708626104389482865950826149248545611345717946332888643) (2074380617472359197189703032672143123380278926100879203465826833402853539213665468390180810414771511465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2074380617472359197189703032672143123380278926100879203465826833402853539213665468390180810414771511465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2074380617472359197189703032672143123380278926100879203465826833402853539213665468390180810414771511465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (691512820943561409719634386289872877603309393025708626104389482865950826149248545611345717946332888643 : Int) * 2074380617472359197189703032672143123380278926100879203465826833402853539213665468390180810414771511465 = (691512820943561409719634386289872877603309393025708626104389482865950826149248545611345717946332888643 : Int) * 2074380617472359197189703032672143123380278926100879203465826833402853539213665468390180810414771511465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082P01LogY ^ 2) * q11EdgeS002G028082P01LogH2)) = q11EdgeS002G028082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P01LogY ^ 2) 1 4 q11EdgeS002G028082P01LogH2 q11EdgeS002G028082P01LogH1 q11EdgeS002G028082P01LogH2_exact hBridge32
theorem q11EdgeS002G028082P01LogH0_exact : hsum (q11EdgeS002G028082P01LogY ^ 2) 0 6 = q11EdgeS002G028082P01LogH0 := by
  have hBridge1 : q11EdgeS002G028082P01LogY = N3.frac (25045202099) (2224068457651) := rfl
  have hInt2 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25045202099 : Int) * (25045202099 : Int) * (4946480504318097980437801 : Int) = (627262148179754005801 : Int) * 2224068457651 * 2224068457651 := rfl
  have hBridge6 : (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) = N3.frac (627262148179754005801) (4946480504318097980437801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P01LogY ^ 2) = (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) := pow_two q11EdgeS002G028082P01LogY
  have hBridge8 : (q11EdgeS002G028082P01LogY ^ 2) = N3.frac (627262148179754005801) (4946480504318097980437801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P01LogH0 = N3.frac (10261317042679921712777491716587768714389057335090996287042673215876220550257989822046593161417308989998354701915996534099906508) (10260883282862362812861233715832913524079948193265110146991030106639650540579582420320378099963539758430626307298960723190888465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P01LogH1 = N3.frac (691512820943561409719634386289872877603309393025708626104389482865950826149248545611345717946332888643) (2074380617472359197189703032672143123380278926100879203465826833402853539213665468390180810414771511465) := rfl
  have hInt19 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2074380617472359197189703032672143123380278926100879203465826833402853539213665468390180810414771511465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10260883282862362812861233715832913524079948193265110146991030106639650540579582420320378099963539758430626307298960723190888465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (627262148179754005801 : Int) * (691512820943561409719634386289872877603309393025708626104389482865950826149248545611345717946332888643 : Int) * (10260883282862362812861233715832913524079948193265110146991030106639650540579582420320378099963539758430626307298960723190888465 : Int) = (433759817558899916258000754855190309109141825886140051643109236570009678407401726215061453769231567728394617035810909018043 : Int) * 4946480504318097980437801 * 2074380617472359197189703032672143123380278926100879203465826833402853539213665468390180810414771511465 := rfl
  have hBridge23 : ((q11EdgeS002G028082P01LogY ^ 2) * q11EdgeS002G028082P01LogH1) = N3.frac (433759817558899916258000754855190309109141825886140051643109236570009678407401726215061453769231567728394617035810909018043) (10260883282862362812861233715832913524079948193265110146991030106639650540579582420320378099963539758430626307298960723190888465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10260883282862362812861233715832913524079948193265110146991030106639650540579582420320378099963539758430626307298960723190888465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10260883282862362812861233715832913524079948193265110146991030106639650540579582420320378099963539758430626307298960723190888465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10260883282862362812861233715832913524079948193265110146991030106639650540579582420320378099963539758430626307298960723190888465 + (433759817558899916258000754855190309109141825886140051643109236570009678407401726215061453769231567728394617035810909018043 : Int) * 1) * (10260883282862362812861233715832913524079948193265110146991030106639650540579582420320378099963539758430626307298960723190888465 : Int) = (10261317042679921712777491716587768714389057335090996287042673215876220550257989822046593161417308989998354701915996534099906508 : Int) * 1 * 10260883282862362812861233715832913524079948193265110146991030106639650540579582420320378099963539758430626307298960723190888465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082P01LogY ^ 2) * q11EdgeS002G028082P01LogH1)) = N3.frac (10261317042679921712777491716587768714389057335090996287042673215876220550257989822046593161417308989998354701915996534099906508) (10260883282862362812861233715832913524079948193265110146991030106639650540579582420320378099963539758430626307298960723190888465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10260883282862362812861233715832913524079948193265110146991030106639650540579582420320378099963539758430626307298960723190888465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10260883282862362812861233715832913524079948193265110146991030106639650540579582420320378099963539758430626307298960723190888465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10261317042679921712777491716587768714389057335090996287042673215876220550257989822046593161417308989998354701915996534099906508 : Int) * 10260883282862362812861233715832913524079948193265110146991030106639650540579582420320378099963539758430626307298960723190888465 = (10261317042679921712777491716587768714389057335090996287042673215876220550257989822046593161417308989998354701915996534099906508 : Int) * 10260883282862362812861233715832913524079948193265110146991030106639650540579582420320378099963539758430626307298960723190888465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082P01LogY ^ 2) * q11EdgeS002G028082P01LogH1)) = q11EdgeS002G028082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P01LogY ^ 2) 0 5 q11EdgeS002G028082P01LogH1 q11EdgeS002G028082P01LogH0 q11EdgeS002G028082P01LogH1_exact hBridge32
theorem q11EdgeS002G028082P01LogP0_exact : (q11EdgeS002G028082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G028082P01LogP0 := by
  have hBridge1 : q11EdgeS002G028082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G028082P01LogP1_exact : (q11EdgeS002G028082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G028082P01LogP1 := by
  have hBridge1 : q11EdgeS002G028082P01LogP1 = N3.frac (627262148179754005801) (4946480504318097980437801) := rfl
  have hBridge2 : q11EdgeS002G028082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082P01LogY = N3.frac (25045202099) (2224068457651) := rfl
  have hInt4 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25045202099 : Int) * (25045202099 : Int) * (4946480504318097980437801 : Int) = (627262148179754005801 : Int) * 2224068457651 * 2224068457651 := rfl
  have hBridge8 : (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) = N3.frac (627262148179754005801) (4946480504318097980437801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P01LogY ^ 2) = (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) := pow_two q11EdgeS002G028082P01LogY
  have hBridge10 : (q11EdgeS002G028082P01LogY ^ 2) = N3.frac (627262148179754005801) (4946480504318097980437801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (627262148179754005801 : Int) * (4946480504318097980437801 : Int) = (627262148179754005801 : Int) * 1 * 4946480504318097980437801 := rfl
  have hBridge15 : (q11EdgeS002G028082P01LogP0 * (q11EdgeS002G028082P01LogY ^ 2)) = N3.frac (627262148179754005801) (4946480504318097980437801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (627262148179754005801 : Int) * 4946480504318097980437801 = (627262148179754005801 : Int) * 4946480504318097980437801 := rfl
  have hBridge19 : (q11EdgeS002G028082P01LogP0 * (q11EdgeS002G028082P01LogY ^ 2)) = q11EdgeS002G028082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P01LogY ^ 2) 0 q11EdgeS002G028082P01LogP0 q11EdgeS002G028082P01LogP1 q11EdgeS002G028082P01LogP0_exact hBridge19
theorem q11EdgeS002G028082P01LogP2_exact : (q11EdgeS002G028082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G028082P01LogP2 := by
  have hBridge1 : q11EdgeS002G028082P01LogP2 = N3.frac (393457802539079671612990943697505941651601) (24467669379599024933295898387422015627675629715601) := rfl
  have hBridge2 : q11EdgeS002G028082P01LogP1 = N3.frac (627262148179754005801) (4946480504318097980437801) := rfl
  have hBridge3 : q11EdgeS002G028082P01LogY = N3.frac (25045202099) (2224068457651) := rfl
  have hInt4 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25045202099 : Int) * (25045202099 : Int) * (4946480504318097980437801 : Int) = (627262148179754005801 : Int) * 2224068457651 * 2224068457651 := rfl
  have hBridge8 : (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) = N3.frac (627262148179754005801) (4946480504318097980437801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P01LogY ^ 2) = (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) := pow_two q11EdgeS002G028082P01LogY
  have hBridge10 : (q11EdgeS002G028082P01LogY ^ 2) = N3.frac (627262148179754005801) (4946480504318097980437801) := hBridge9.trans hBridge8
  have hInt11 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24467669379599024933295898387422015627675629715601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (627262148179754005801 : Int) * (627262148179754005801 : Int) * (24467669379599024933295898387422015627675629715601 : Int) = (393457802539079671612990943697505941651601 : Int) * 4946480504318097980437801 * 4946480504318097980437801 := rfl
  have hBridge15 : (q11EdgeS002G028082P01LogP1 * (q11EdgeS002G028082P01LogY ^ 2)) = N3.frac (393457802539079671612990943697505941651601) (24467669379599024933295898387422015627675629715601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24467669379599024933295898387422015627675629715601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24467669379599024933295898387422015627675629715601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (393457802539079671612990943697505941651601 : Int) * 24467669379599024933295898387422015627675629715601 = (393457802539079671612990943697505941651601 : Int) * 24467669379599024933295898387422015627675629715601 := rfl
  have hBridge19 : (q11EdgeS002G028082P01LogP1 * (q11EdgeS002G028082P01LogY ^ 2)) = q11EdgeS002G028082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P01LogY ^ 2) 1 q11EdgeS002G028082P01LogP1 q11EdgeS002G028082P01LogP2 q11EdgeS002G028082P01LogP1_exact hBridge19
theorem q11EdgeS002G028082P01LogP3_exact : (q11EdgeS002G028082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G028082P01LogP3 := by
  have hBridge1 : q11EdgeS002G028082P01LogP3 = N3.frac (246801186438748584879157763868567388323507858323821853674937401) (121028849572287468385628334999856931856826903412747206914476670951099833401) := rfl
  have hBridge2 : q11EdgeS002G028082P01LogP2 = N3.frac (393457802539079671612990943697505941651601) (24467669379599024933295898387422015627675629715601) := rfl
  have hBridge3 : q11EdgeS002G028082P01LogY = N3.frac (25045202099) (2224068457651) := rfl
  have hInt4 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25045202099 : Int) * (25045202099 : Int) * (4946480504318097980437801 : Int) = (627262148179754005801 : Int) * 2224068457651 * 2224068457651 := rfl
  have hBridge8 : (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) = N3.frac (627262148179754005801) (4946480504318097980437801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P01LogY ^ 2) = (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) := pow_two q11EdgeS002G028082P01LogY
  have hBridge10 : (q11EdgeS002G028082P01LogY ^ 2) = N3.frac (627262148179754005801) (4946480504318097980437801) := hBridge9.trans hBridge8
  have hInt11 : (24467669379599024933295898387422015627675629715601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (121028849572287468385628334999856931856826903412747206914476670951099833401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (393457802539079671612990943697505941651601 : Int) * (627262148179754005801 : Int) * (121028849572287468385628334999856931856826903412747206914476670951099833401 : Int) = (246801186438748584879157763868567388323507858323821853674937401 : Int) * 24467669379599024933295898387422015627675629715601 * 4946480504318097980437801 := rfl
  have hBridge15 : (q11EdgeS002G028082P01LogP2 * (q11EdgeS002G028082P01LogY ^ 2)) = N3.frac (246801186438748584879157763868567388323507858323821853674937401) (121028849572287468385628334999856931856826903412747206914476670951099833401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (121028849572287468385628334999856931856826903412747206914476670951099833401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (121028849572287468385628334999856931856826903412747206914476670951099833401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246801186438748584879157763868567388323507858323821853674937401 : Int) * 121028849572287468385628334999856931856826903412747206914476670951099833401 = (246801186438748584879157763868567388323507858323821853674937401 : Int) * 121028849572287468385628334999856931856826903412747206914476670951099833401 := rfl
  have hBridge19 : (q11EdgeS002G028082P01LogP2 * (q11EdgeS002G028082P01LogY ^ 2)) = q11EdgeS002G028082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P01LogY ^ 2) 2 q11EdgeS002G028082P01LogP2 q11EdgeS002G028082P01LogP3 q11EdgeS002G028082P01LogP2_exact hBridge19
theorem q11EdgeS002G028082P01LogP4_exact : (q11EdgeS002G028082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G028082P01LogP4 := by
  have hBridge1 : q11EdgeS002G028082P01LogP4 = N3.frac (154809042378881409682065315052623035252978308629343426735292287538772618747665863201) (598666844869367733676681971911152416559965058037771775892013516133579664996728850906257088142791201) := rfl
  have hBridge2 : q11EdgeS002G028082P01LogP3 = N3.frac (246801186438748584879157763868567388323507858323821853674937401) (121028849572287468385628334999856931856826903412747206914476670951099833401) := rfl
  have hBridge3 : q11EdgeS002G028082P01LogY = N3.frac (25045202099) (2224068457651) := rfl
  have hInt4 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25045202099 : Int) * (25045202099 : Int) * (4946480504318097980437801 : Int) = (627262148179754005801 : Int) * 2224068457651 * 2224068457651 := rfl
  have hBridge8 : (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) = N3.frac (627262148179754005801) (4946480504318097980437801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P01LogY ^ 2) = (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) := pow_two q11EdgeS002G028082P01LogY
  have hBridge10 : (q11EdgeS002G028082P01LogY ^ 2) = N3.frac (627262148179754005801) (4946480504318097980437801) := hBridge9.trans hBridge8
  have hInt11 : (121028849572287468385628334999856931856826903412747206914476670951099833401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (598666844869367733676681971911152416559965058037771775892013516133579664996728850906257088142791201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (246801186438748584879157763868567388323507858323821853674937401 : Int) * (627262148179754005801 : Int) * (598666844869367733676681971911152416559965058037771775892013516133579664996728850906257088142791201 : Int) = (154809042378881409682065315052623035252978308629343426735292287538772618747665863201 : Int) * 121028849572287468385628334999856931856826903412747206914476670951099833401 * 4946480504318097980437801 := rfl
  have hBridge15 : (q11EdgeS002G028082P01LogP3 * (q11EdgeS002G028082P01LogY ^ 2)) = N3.frac (154809042378881409682065315052623035252978308629343426735292287538772618747665863201) (598666844869367733676681971911152416559965058037771775892013516133579664996728850906257088142791201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (598666844869367733676681971911152416559965058037771775892013516133579664996728850906257088142791201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (598666844869367733676681971911152416559965058037771775892013516133579664996728850906257088142791201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (154809042378881409682065315052623035252978308629343426735292287538772618747665863201 : Int) * 598666844869367733676681971911152416559965058037771775892013516133579664996728850906257088142791201 = (154809042378881409682065315052623035252978308629343426735292287538772618747665863201 : Int) * 598666844869367733676681971911152416559965058037771775892013516133579664996728850906257088142791201 := rfl
  have hBridge19 : (q11EdgeS002G028082P01LogP3 * (q11EdgeS002G028082P01LogY ^ 2)) = q11EdgeS002G028082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P01LogY ^ 2) 3 q11EdgeS002G028082P01LogP3 q11EdgeS002G028082P01LogP4 q11EdgeS002G028082P01LogP3_exact hBridge19
theorem q11EdgeS002G028082P01LogP5_exact : (q11EdgeS002G028082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G028082P01LogP5 := by
  have hBridge1 : q11EdgeS002G028082P01LogP5 = N3.frac (97105852480227728376260990352086084334692990967378984075546234377601094464921052660521306677042226429001) (2961293876727954635746387796777175620225093273669584458006069294845497991509258995763456883106360680643759396045876110589001) := rfl
  have hBridge2 : q11EdgeS002G028082P01LogP4 = N3.frac (154809042378881409682065315052623035252978308629343426735292287538772618747665863201) (598666844869367733676681971911152416559965058037771775892013516133579664996728850906257088142791201) := rfl
  have hBridge3 : q11EdgeS002G028082P01LogY = N3.frac (25045202099) (2224068457651) := rfl
  have hInt4 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25045202099 : Int) * (25045202099 : Int) * (4946480504318097980437801 : Int) = (627262148179754005801 : Int) * 2224068457651 * 2224068457651 := rfl
  have hBridge8 : (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) = N3.frac (627262148179754005801) (4946480504318097980437801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P01LogY ^ 2) = (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) := pow_two q11EdgeS002G028082P01LogY
  have hBridge10 : (q11EdgeS002G028082P01LogY ^ 2) = N3.frac (627262148179754005801) (4946480504318097980437801) := hBridge9.trans hBridge8
  have hInt11 : (598666844869367733676681971911152416559965058037771775892013516133579664996728850906257088142791201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2961293876727954635746387796777175620225093273669584458006069294845497991509258995763456883106360680643759396045876110589001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (154809042378881409682065315052623035252978308629343426735292287538772618747665863201 : Int) * (627262148179754005801 : Int) * (2961293876727954635746387796777175620225093273669584458006069294845497991509258995763456883106360680643759396045876110589001 : Int) = (97105852480227728376260990352086084334692990967378984075546234377601094464921052660521306677042226429001 : Int) * 598666844869367733676681971911152416559965058037771775892013516133579664996728850906257088142791201 * 4946480504318097980437801 := rfl
  have hBridge15 : (q11EdgeS002G028082P01LogP4 * (q11EdgeS002G028082P01LogY ^ 2)) = N3.frac (97105852480227728376260990352086084334692990967378984075546234377601094464921052660521306677042226429001) (2961293876727954635746387796777175620225093273669584458006069294845497991509258995763456883106360680643759396045876110589001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2961293876727954635746387796777175620225093273669584458006069294845497991509258995763456883106360680643759396045876110589001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2961293876727954635746387796777175620225093273669584458006069294845497991509258995763456883106360680643759396045876110589001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97105852480227728376260990352086084334692990967378984075546234377601094464921052660521306677042226429001 : Int) * 2961293876727954635746387796777175620225093273669584458006069294845497991509258995763456883106360680643759396045876110589001 = (97105852480227728376260990352086084334692990967378984075546234377601094464921052660521306677042226429001 : Int) * 2961293876727954635746387796777175620225093273669584458006069294845497991509258995763456883106360680643759396045876110589001 := rfl
  have hBridge19 : (q11EdgeS002G028082P01LogP4 * (q11EdgeS002G028082P01LogY ^ 2)) = q11EdgeS002G028082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P01LogY ^ 2) 4 q11EdgeS002G028082P01LogP4 q11EdgeS002G028082P01LogP5 q11EdgeS002G028082P01LogP4_exact hBridge19
theorem q11EdgeS002G028082P01LogP6_exact : (q11EdgeS002G028082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G028082P01LogP6 := by
  have hBridge1 : q11EdgeS002G028082P01LogP6 = N3.frac (60910825627573938400495926341204263911127563470692518605189207754286730037772302901171077516954622680666685157188601268634801) (14647982428791388519185917524869750255563406368503829638684476544463226722901599624576364371960149355133992666352793646462573088793402435409955226801) := rfl
  have hBridge2 : q11EdgeS002G028082P01LogP5 = N3.frac (97105852480227728376260990352086084334692990967378984075546234377601094464921052660521306677042226429001) (2961293876727954635746387796777175620225093273669584458006069294845497991509258995763456883106360680643759396045876110589001) := rfl
  have hBridge3 : q11EdgeS002G028082P01LogY = N3.frac (25045202099) (2224068457651) := rfl
  have hInt4 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25045202099 : Int) * (25045202099 : Int) * (4946480504318097980437801 : Int) = (627262148179754005801 : Int) * 2224068457651 * 2224068457651 := rfl
  have hBridge8 : (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) = N3.frac (627262148179754005801) (4946480504318097980437801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P01LogY ^ 2) = (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) := pow_two q11EdgeS002G028082P01LogY
  have hBridge10 : (q11EdgeS002G028082P01LogY ^ 2) = N3.frac (627262148179754005801) (4946480504318097980437801) := hBridge9.trans hBridge8
  have hInt11 : (2961293876727954635746387796777175620225093273669584458006069294845497991509258995763456883106360680643759396045876110589001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14647982428791388519185917524869750255563406368503829638684476544463226722901599624576364371960149355133992666352793646462573088793402435409955226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97105852480227728376260990352086084334692990967378984075546234377601094464921052660521306677042226429001 : Int) * (627262148179754005801 : Int) * (14647982428791388519185917524869750255563406368503829638684476544463226722901599624576364371960149355133992666352793646462573088793402435409955226801 : Int) = (60910825627573938400495926341204263911127563470692518605189207754286730037772302901171077516954622680666685157188601268634801 : Int) * 2961293876727954635746387796777175620225093273669584458006069294845497991509258995763456883106360680643759396045876110589001 * 4946480504318097980437801 := rfl
  have hBridge15 : (q11EdgeS002G028082P01LogP5 * (q11EdgeS002G028082P01LogY ^ 2)) = N3.frac (60910825627573938400495926341204263911127563470692518605189207754286730037772302901171077516954622680666685157188601268634801) (14647982428791388519185917524869750255563406368503829638684476544463226722901599624576364371960149355133992666352793646462573088793402435409955226801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14647982428791388519185917524869750255563406368503829638684476544463226722901599624576364371960149355133992666352793646462573088793402435409955226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14647982428791388519185917524869750255563406368503829638684476544463226722901599624576364371960149355133992666352793646462573088793402435409955226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60910825627573938400495926341204263911127563470692518605189207754286730037772302901171077516954622680666685157188601268634801 : Int) * 14647982428791388519185917524869750255563406368503829638684476544463226722901599624576364371960149355133992666352793646462573088793402435409955226801 = (60910825627573938400495926341204263911127563470692518605189207754286730037772302901171077516954622680666685157188601268634801 : Int) * 14647982428791388519185917524869750255563406368503829638684476544463226722901599624576364371960149355133992666352793646462573088793402435409955226801 := rfl
  have hBridge19 : (q11EdgeS002G028082P01LogP5 * (q11EdgeS002G028082P01LogY ^ 2)) = q11EdgeS002G028082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P01LogY ^ 2) 5 q11EdgeS002G028082P01LogP5 q11EdgeS002G028082P01LogP6 q11EdgeS002G028082P01LogP5_exact hBridge19
def q11EdgeS002G028082P01LogPositive : QI := ⟨((387252746209 : Rat) / 274877906944), ((774505492419 : Rat) / 549755813888)⟩
theorem q11EdgeS002G028082P01LogPositive_exact : logPos q11EdgeS002G028082P01LogArgument q11EdgeS002G028082P01LogK = q11EdgeS002G028082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G028082P01LogArgument q11EdgeS002G028082P01LogK q11EdgeS002G028082P01LogDown q11EdgeS002G028082P01LogUp q11EdgeS002G028082P01LogY q11EdgeS002G028082P01LogH0 q11EdgeS002G028082P01LogP6 q11EdgeS002G028082P01LogPositive
    q11EdgeS002G028082P01LogDown_exact q11EdgeS002G028082P01LogUp_exact q11EdgeS002G028082P01LogY_exact q11EdgeS002G028082P01LogH0_exact q11EdgeS002G028082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P01LogDown = N3.frac (1124556829875) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G028082P01LogUp = N3.frac (281139207469) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G028082P01LogY = N3.frac (25045202099) (2224068457651) := rfl
  have hBridge7 : q11EdgeS002G028082P01LogH0 = N3.frac (10261317042679921712777491716587768714389057335090996287042673215876220550257989822046593161417308989998354701915996534099906508) (10260883282862362812861233715832913524079948193265110146991030106639650540579582420320378099963539758430626307298960723190888465) := rfl
  have hBridge8 : q11EdgeS002G028082P01LogP6 = N3.frac (60910825627573938400495926341204263911127563470692518605189207754286730037772302901171077516954622680666685157188601268634801) (14647982428791388519185917524869750255563406368503829638684476544463226722901599624576364371960149355133992666352793646462573088793402435409955226801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1124556829875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1124556829874 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G028082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2224068457651 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2224068457650 rfl
  have hInt15 : (0 : Int) * 2224068457651 ≤ (25045202099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25045202099 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G028082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10260883282862362812861233715832913524079948193265110146991030106639650540579582420320378099963539758430626307298960723190888465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22820906857052624821717862016661547600322149427011117590368970227805753632228460261183576922071067769867220175556345139382386855608916895715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25045202099 : Int) * (10261317042679921712777491716587768714389057335090996287042673215876220550257989822046593161417308989998354701915996534099906508 : Int) * (22820906857052624821717862016661547600322149427011117590368970227805753632228460261183576922071067769867220175556345139382386855608916895715 : Int) = (256996759135831647866010510660239098123343350271452366564242365728834199049508341682641971522127832931238363186973035717515703549865360292 : Int) * 2224068457651 * 10260883282862362812861233715832913524079948193265110146991030106639650540579582420320378099963539758430626307298960723190888465 := rfl
  have hBridge21 : (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogH0) = N3.frac (256996759135831647866010510660239098123343350271452366564242365728834199049508341682641971522127832931238363186973035717515703549865360292) (22820906857052624821717862016661547600322149427011117590368970227805753632228460261183576922071067769867220175556345139382386855608916895715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (22820906857052624821717862016661547600322149427011117590368970227805753632228460261183576922071067769867220175556345139382386855608916895715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22820906857052624821717862016661547600322149427011117590368970227805753632228460261183576922071067769867220175556345139382386855608916895715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (256996759135831647866010510660239098123343350271452366564242365728834199049508341682641971522127832931238363186973035717515703549865360292 : Int) * (22820906857052624821717862016661547600322149427011117590368970227805753632228460261183576922071067769867220175556345139382386855608916895715 : Int) = (513993518271663295732021021320478196246686700542904733128484731457668398099016683365283943044255665862476726373946071435031407099730720584 : Int) * 1 * 22820906857052624821717862016661547600322149427011117590368970227805753632228460261183576922071067769867220175556345139382386855608916895715 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogH0)) = N3.frac (513993518271663295732021021320478196246686700542904733128484731457668398099016683365283943044255665862476726373946071435031407099730720584) (22820906857052624821717862016661547600322149427011117590368970227805753632228460261183576922071067769867220175556345139382386855608916895715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14647982428791388519185917524869750255563406368503829638684476544463226722901599624576364371960149355133992666352793646462573088793402435409955226801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32578115688101012399896532411656356885556468284034063328995844352880614781290487836472275343014396647908461327896802808723087101689601627106766269162265968704451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25045202099 : Int) * (60910825627573938400495926341204263911127563470692518605189207754286730037772302901171077516954622680666685157188601268634801 : Int) * (32578115688101012399896532411656356885556468284034063328995844352880614781290487836472275343014396647908461327896802808723087101689601627106766269162265968704451 : Int) = (1525523937859537794305797277041678420694722002092943991954281298339809087389861229904473660185723624049586269818192101432086380869647299 : Int) * 2224068457651 * 14647982428791388519185917524869750255563406368503829638684476544463226722901599624576364371960149355133992666352793646462573088793402435409955226801 := rfl
  have hBridge31 : (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogP6) = N3.frac (1525523937859537794305797277041678420694722002092943991954281298339809087389861229904473660185723624049586269818192101432086380869647299) (32578115688101012399896532411656356885556468284034063328995844352880614781290487836472275343014396647908461327896802808723087101689601627106766269162265968704451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2224068457651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (25045202099 : Int) * (25045202099 : Int) * (4946480504318097980437801 : Int) = (627262148179754005801 : Int) * 2224068457651 * 2224068457651 := rfl
  have hBridge36 : (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) = N3.frac (627262148179754005801) (4946480504318097980437801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G028082P01LogY ^ 2) = (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogY) := pow_two q11EdgeS002G028082P01LogY
  have hBridge38 : (q11EdgeS002G028082P01LogY ^ 2) = N3.frac (627262148179754005801) (4946480504318097980437801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4946480504318097980437801 - (627262148179754005801 : Int) * 1) * (4946480504318097980437801 : Int) = (4945853242169918226432000 : Int) * 1 * 4946480504318097980437801 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G028082P01LogY ^ 2)) = N3.frac (4945853242169918226432000) (4946480504318097980437801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (32578115688101012399896532411656356885556468284034063328995844352880614781290487836472275343014396647908461327896802808723087101689601627106766269162265968704451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4946480504318097980437801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32573984464130286596774374956713065663825873590144433918283813423693003767331997268581922839998867754044346934060454356608918254683828722408249664748736479232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4945853242169918226432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1525523937859537794305797277041678420694722002092943991954281298339809087389861229904473660185723624049586269818192101432086380869647299 : Int) * 4946480504318097980437801 * (32573984464130286596774374956713065663825873590144433918283813423693003767331997268581922839998867754044346934060454356608918254683828722408249664748736479232000 : Int) = (1525523937859537794305797277041678420694722002092943991954281298339809087389861229904473660185723624049586269818192101432086380869647299 : Int) * 32578115688101012399896532411656356885556468284034063328995844352880614781290487836472275343014396647908461327896802808723087101689601627106766269162265968704451 * (4945853242169918226432000 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogP6) / ((1 : Rat) - (q11EdgeS002G028082P01LogY ^ 2))) = N3.frac (1525523937859537794305797277041678420694722002092943991954281298339809087389861229904473660185723624049586269818192101432086380869647299) (32573984464130286596774374956713065663825873590144433918283813423693003767331997268581922839998867754044346934060454356608918254683828722408249664748736479232000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (32573984464130286596774374956713065663825873590144433918283813423693003767331997268581922839998867754044346934060454356608918254683828722408249664748736479232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16286992232065143298387187478356532831912936795072216959141906711846501883665998634290961419999433877022173467030227178304459127341914361204124832374368239616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1525523937859537794305797277041678420694722002092943991954281298339809087389861229904473660185723624049586269818192101432086380869647299 : Int) * (16286992232065143298387187478356532831912936795072216959141906711846501883665998634290961419999433877022173467030227178304459127341914361204124832374368239616000 : Int) = (1525523937859537794305797277041678420694722002092943991954281298339809087389861229904473660185723624049586269818192101432086380869647299 : Int) * 1 * 32573984464130286596774374956713065663825873590144433918283813423693003767331997268581922839998867754044346934060454356608918254683828722408249664748736479232000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogP6) / ((1 : Rat) - (q11EdgeS002G028082P01LogY ^ 2)))) = N3.frac (1525523937859537794305797277041678420694722002092943991954281298339809087389861229904473660185723624049586269818192101432086380869647299) (16286992232065143298387187478356532831912936795072216959141906711846501883665998634290961419999433877022173467030227178304459127341914361204124832374368239616000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G028082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G028082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G028082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G028082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((281139207469 : Int) * 1099511627776 - (1124556829875 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G028082P01LogUp - q11EdgeS002G028082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1124556829875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1124556829875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1124556829875 : Int) = (1 : Int) * 1099511627776 * (1124556829875 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G028082P01LogUp - q11EdgeS002G028082P01LogDown) / q11EdgeS002G028082P01LogDown) = N3.frac (1) (1124556829875) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (22820906857052624821717862016661547600322149427011117590368970227805753632228460261183576922071067769867220175556345139382386855608916895715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16286992232065143298387187478356532831912936795072216959141906711846501883665998634290961419999433877022173467030227178304459127341914361204124832374368239616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (418032800623005344658604478611151009352432044406853568617975605604060215014093964946801343113318802843569118987109164243147784268442468604239204030942118150144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((513993518271663295732021021320478196246686700542904733128484731457668398099016683365283943044255665862476726373946071435031407099730720584 : Int) * 16286992232065143298387187478356532831912936795072216959141906711846501883665998634290961419999433877022173467030227178304459127341914361204124832374368239616000 - (1525523937859537794305797277041678420694722002092943991954281298339809087389861229904473660185723624049586269818192101432086380869647299 : Int) * 22820906857052624821717862016661547600322149427011117590368970227805753632228460261183576922071067769867220175556345139382386855608916895715) * (418032800623005344658604478611151009352432044406853568617975605604060215014093964946801343113318802843569118987109164243147784268442468604239204030942118150144000 : Int) = (9415320402956403759077315454824465808865888978709785477488214299920979736096232850206811111998546620543124558935489806073101068202332131350789725762219291187059 : Int) * 22820906857052624821717862016661547600322149427011117590368970227805753632228460261183576922071067769867220175556345139382386855608916895715 * 16286992232065143298387187478356532831912936795072216959141906711846501883665998634290961419999433877022173467030227178304459127341914361204124832374368239616000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogP6) / ((1 : Rat) - (q11EdgeS002G028082P01LogY ^ 2))))) = N3.frac (9415320402956403759077315454824465808865888978709785477488214299920979736096232850206811111998546620543124558935489806073101068202332131350789725762219291187059) (418032800623005344658604478611151009352432044406853568617975605604060215014093964946801343113318802843569118987109164243147784268442468604239204030942118150144000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G028082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (418032800623005344658604478611151009352432044406853568617975605604060215014093964946801343113318802843569118987109164243147784268442468604239204030942118150144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1594668581478139284738939203686336553010681321742452883216764852920761928612113818919377682164454661726261592815815598461714875291604875962216201900261376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((9415320402956403759077315454824465808865888978709785477488214299920979736096232850206811111998546620543124558935489806073101068202332131350789725762219291187059 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 418032800623005344658604478611151009352432044406853568617975605604060215014093964946801343113318802843569118987109164243147784268442468604239204030942118150144000) * (1594668581478139284738939203686336553010681321742452883216764852920761928612113818919377682164454661726261592815815598461714875291604875962216201900261376000000000000000000000 : Int) = (2246596659354340404860551551020880772388975163039853198288665017688064697291446417011749273477612701082503947391305909959367386852310828057810350445841223171847058742673902459 : Int) * 418032800623005344658604478611151009352432044406853568617975605604060215014093964946801343113318802843569118987109164243147784268442468604239204030942118150144000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogP6) / ((1 : Rat) - (q11EdgeS002G028082P01LogY ^ 2))))) + ((q11EdgeS002G028082P01LogK : Rat) * L2.lo)) = N3.frac (2246596659354340404860551551020880772388975163039853198288665017688064697291446417011749273477612701082503947391305909959367386852310828057810350445841223171847058742673902459) (1594668581478139284738939203686336553010681321742452883216764852920761928612113818919377682164454661726261592815815598461714875291604875962216201900261376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (22820906857052624821717862016661547600322149427011117590368970227805753632228460261183576922071067769867220175556345139382386855608916895715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16286992232065143298387187478356532831912936795072216959141906711846501883665998634290961419999433877022173467030227178304459127341914361204124832374368239616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1254098401869016033975813435833453028057296133220560705853926816812180645042281894840404029339956408530707356961327492729443352805327405812717612092826354450432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((513993518271663295732021021320478196246686700542904733128484731457668398099016683365283943044255665862476726373946071435031407099730720584 : Int) * 16286992232065143298387187478356532831912936795072216959141906711846501883665998634290961419999433877022173467030227178304459127341914361204124832374368239616000 + (1525523937859537794305797277041678420694722002092943991954281298339809087389861229904473660185723624049586269818192101432086380869647299 : Int) * 22820906857052624821717862016661547600322149427011117590368970227805753632228460261183576922071067769867220175556345139382386855608916895715) * (1254098401869016033975813435833453028057296133220560705853926816812180645042281894840404029339956408530707356961327492729443352805327405812717612092826354450432000 : Int) = (28245961208869211277232181295159827795417990028910020850941429886951261521663459509940377666595097900258778965750138019657406840892548395635989718589311799245223 : Int) * 22820906857052624821717862016661547600322149427011117590368970227805753632228460261183576922071067769867220175556345139382386855608916895715 * 16286992232065143298387187478356532831912936795072216959141906711846501883665998634290961419999433877022173467030227178304459127341914361204124832374368239616000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogP6) / ((1 : Rat) - (q11EdgeS002G028082P01LogY ^ 2))))) = N3.frac (28245961208869211277232181295159827795417990028910020850941429886951261521663459509940377666595097900258778965750138019657406840892548395635989718589311799245223) (1254098401869016033975813435833453028057296133220560705853926816812180645042281894840404029339956408530707356961327492729443352805327405812717612092826354450432000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1254098401869016033975813435833453028057296133220560705853926816812180645042281894840404029339956408530707356961327492729443352805327405812717612092826354450432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1124556829875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (139344266874335114886201492870383669784144014802284522872658535201353405004697988315600447704439600947856372995703054747715928089480822868079734676980706050048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((28245961208869211277232181295159827795417990028910020850941429886951261521663459509940377666595097900258778965750138019657406840892548395635989718589311799245223 : Int) * 1124556829875 + (1 : Int) * 1254098401869016033975813435833453028057296133220560705853926816812180645042281894840404029339956408530707356961327492729443352805327405812717612092826354450432000) * (139344266874335114886201492870383669784144014802284522872658535201353405004697988315600447704439600947856372995703054747715928089480822868079734676980706050048000 : Int) = (3138440134442711635473809831133415079799796917954434480615616158324142802336016912032436722441865617411195033847798631411860738028098432971478889678653945542703 : Int) * 1254098401869016033975813435833453028057296133220560705853926816812180645042281894840404029339956408530707356961327492729443352805327405812717612092826354450432000 * 1124556829875 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogP6) / ((1 : Rat) - (q11EdgeS002G028082P01LogY ^ 2))))) + ((q11EdgeS002G028082P01LogUp - q11EdgeS002G028082P01LogDown) / q11EdgeS002G028082P01LogDown)) = N3.frac (3138440134442711635473809831133415079799796917954434480615616158324142802336016912032436722441865617411195033847798631411860738028098432971478889678653945542703) (139344266874335114886201492870383669784144014802284522872658535201353405004697988315600447704439600947856372995703054747715928089480822868079734676980706050048000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G028082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (139344266874335114886201492870383669784144014802284522872658535201353405004697988315600447704439600947856372995703054747715928089480822868079734676980706050048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (531556193826046428246313067895445517670227107247484294405588284306920642870704606306459227388151553908753864271938532820571625097201625320738733966753792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3138440134442711635473809831133415079799796917954434480615616158324142802336016912032436722441865617411195033847798631411860738028098432971478889678653945542703 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 139344266874335114886201492870383669784144014802284522872658535201353405004697988315600447704439600947856372995703054747715928089480822868079734676980706050048000) * (531556193826046428246313067895445517670227107247484294405588284306920642870704606306459227388151553908753864271938532820571625097201625320738733966753792000000000000000000000 : Int) = (748865553118586148885020707995910084173820770101286693312641526108659347298834099627465084116453224276423108436306050814613372348618000293015262628027889365908563963701110487 : Int) * 139344266874335114886201492870383669784144014802284522872658535201353405004697988315600447704439600947856372995703054747715928089480822868079734676980706050048000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogP6) / ((1 : Rat) - (q11EdgeS002G028082P01LogY ^ 2))))) + ((q11EdgeS002G028082P01LogUp - q11EdgeS002G028082P01LogDown) / q11EdgeS002G028082P01LogDown)) + ((q11EdgeS002G028082P01LogK : Rat) * L2.hi)) = N3.frac (748865553118586148885020707995910084173820770101286693312641526108659347298834099627465084116453224276423108436306050814613372348618000293015262628027889365908563963701110487) (531556193826046428246313067895445517670227107247484294405588284306920642870704606306459227388151553908753864271938532820571625097201625320738733966753792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1594668581478139284738939203686336553010681321742452883216764852920761928612113818919377682164454661726261592815815598461714875291604875962216201900261376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1549010984836 : Int) * 1594668581478139284738939203686336553010681321742452883216764852920761928612113818919377682164454661726261592815815598461714875291604875962216201900261376000000000000000000000 ≤ (2246596659354340404860551551020880772388975163039853198288665017688064697291446417011749273477612701082503947391305909959367386852310828057810350445841223171847058742673902459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 334953660787057092028346998601242730756862228521150639571721415173794966041148664754417588248326737971687360041239920311987867741369018328601935747954998675274407449339101184 rfl
  have hInt114 : (2246596659354340404860551551020880772388975163039853198288665017688064697291446417011749273477612701082503947391305909959367386852310828057810350445841223171847058742673902459 : Int) * 1099511627776 < ((1549010984836 : Int)+1) * 1594668581478139284738939203686336553010681321742452883216764852920761928612113818919377682164454661726261592815815598461714875291604875962216201900261376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1259714920691082192710592205085093822253819093221302243645043437746966962570965154164960093916127923754574232774575678149727007550235857633614266152306377324725592550660898815 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogP6) / ((1 : Rat) - (q11EdgeS002G028082P01LogY ^ 2))))) + ((q11EdgeS002G028082P01LogK : Rat) * L2.lo))) = N3.frac (1549010984836) 1099511627776 := root129_rdn_cert (1549010984836 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (531556193826046428246313067895445517670227107247484294405588284306920642870704606306459227388151553908753864271938532820571625097201625320738733966753792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1549010984838 : Int)-1) * 531556193826046428246313067895445517670227107247484294405588284306920642870704606306459227388151553908753864271938532820571625097201625320738733966753792000000000000000000000 < (748865553118586148885020707995910084173820770101286693312641526108659347298834099627465084116453224276423108436306050814613372348618000293015262628027889365908563963701110487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99812840348545997104167127255073868464337388340620259492545009663484517488720982579485582722851604399689240171219434011930155352674073141249275611513740907622569100194086911 rfl
  have hInt118 : (748865553118586148885020707995910084173820770101286693312641526108659347298834099627465084116453224276423108436306050814613372348618000293015262628027889365908563963701110487 : Int) * 1099511627776 ≤ (1549010984838 : Int) * 531556193826046428246313067895445517670227107247484294405588284306920642870704606306459227388151553908753864271938532820571625097201625320738733966753792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431743353477500431142145940640371649205889718906864034913043274643436125381983623726973644665299949509064624100719098808641469744527552179489458355240051092377430899805913088 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogP6) / ((1 : Rat) - (q11EdgeS002G028082P01LogY ^ 2))))) + ((q11EdgeS002G028082P01LogUp - q11EdgeS002G028082P01LogDown) / q11EdgeS002G028082P01LogDown)) + ((q11EdgeS002G028082P01LogK : Rat) * L2.hi))) = N3.frac (1549010984838) 1099511627776 := root129_rup_cert (1549010984838 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G028082P01LogPositive.lo = N3.frac (387252746209) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G028082P01LogPositive.hi = N3.frac (774505492419) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1549010984836 : Int) * 274877906944 = (387252746209 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogP6) / ((1 : Rat) - (q11EdgeS002G028082P01LogY ^ 2))))) + ((q11EdgeS002G028082P01LogK : Rat) * L2.lo))) = q11EdgeS002G028082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1549010984838 : Int) * 549755813888 = (774505492419 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082P01LogY * q11EdgeS002G028082P01LogP6) / ((1 : Rat) - (q11EdgeS002G028082P01LogY ^ 2))))) + ((q11EdgeS002G028082P01LogUp - q11EdgeS002G028082P01LogDown) / q11EdgeS002G028082P01LogDown)) + ((q11EdgeS002G028082P01LogK : Rat) * L2.hi))) = q11EdgeS002G028082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G028082P01LogValue : QI := ⟨((387252746209 : Rat) / 274877906944), ((774505492419 : Rat) / 549755813888)⟩
theorem q11EdgeS002G028082P01LogValue_exact : logI q11EdgeS002G028082P01LogArgument = q11EdgeS002G028082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G028082P01LogArgument q11EdgeS002G028082P01LogK q11EdgeS002G028082P01LogPositive q11EdgeS002G028082P01LogValue q11EdgeS002G028082P01LogK_exact q11EdgeS002G028082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P01LogArgument = N3.frac (6329710492740986925994245803201332137809) (1547185100461996014603835514158506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1547185100461996014603835514158506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1547185100461996014603835514158506249999 rfl
  have hInt7 : (0 : Int) * 1547185100461996014603835514158506250000 < (6329710492740986925994245803201332137809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6329710492740986925994245803201332137808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G028082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082P01LogPositive.lo = N3.frac (387252746209) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G028082P01LogPositive.hi = N3.frac (774505492419) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G028082P01LogValue.lo = N3.frac (387252746209) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G028082P01LogValue.hi = N3.frac (774505492419) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (387252746209 : Int) * 274877906944 = (387252746209 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G028082P01LogPositive.lo = q11EdgeS002G028082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (774505492419 : Int) * 549755813888 = (774505492419 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G028082P01LogPositive.hi = q11EdgeS002G028082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G028082P01AtanMagnitude : Rat := ((79208826866267741303 : Rat) / 7461383196875000000)
def q11EdgeS002G028082P01AtanReduced : Rat := ((7461383196875000000 : Rat) / 79208826866267741303)
def q11EdgeS002G028082P01AtanRatio : Rat := ((7461383196875000000 : Rat) / 79208826866267741303)
def q11EdgeS002G028082P01AtanDown : Rat := ((6473298107 : Rat) / 68719476736)
def q11EdgeS002G028082P01AtanUp : Rat := ((103572769713 : Rat) / 1099511627776)
def q11EdgeS002G028082P01AtanIndex : Nat := 0
theorem q11EdgeS002G028082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G028082P01AtanArgument = q11EdgeS002G028082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G028082P01AtanArgument = N3.frac (79208826866267741303) (7461383196875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7461383196875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7461383196874999999 rfl
  have hInt5 : (0 : Int) * 7461383196875000000 ≤ (79208826866267741303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79208826866267741303 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G028082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G028082P01AtanMagnitude = N3.frac (79208826866267741303) (7461383196875000000) := rfl
  have hInt8 : (7461383196875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7461383196875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79208826866267741303 : Int) * 7461383196875000000 = (79208826866267741303 : Int) * 7461383196875000000 := rfl
  have hBridge11 : q11EdgeS002G028082P01AtanArgument = q11EdgeS002G028082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G028082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G028082P01AtanMagnitude = q11EdgeS002G028082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G028082P01AtanMagnitude = N3.frac (79208826866267741303) (7461383196875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7461383196875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7461383196874999999 rfl
  have hInt5 : (1 : Int) * 7461383196875000000 < (79208826866267741303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71747443669392741302 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G028082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7461383196875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79208826866267741303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79208826866267741303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7461383196875000000 * (79208826866267741303 : Int) = (7461383196875000000 : Int) * 1 * (79208826866267741303 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G028082P01AtanMagnitude) = N3.frac (7461383196875000000) (79208826866267741303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G028082P01AtanReduced = N3.frac (7461383196875000000) (79208826866267741303) := rfl
  have hInt14 : (79208826866267741303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79208826866267741303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7461383196875000000 : Int) * 79208826866267741303 = (7461383196875000000 : Int) * 79208826866267741303 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G028082P01AtanMagnitude) = q11EdgeS002G028082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G028082P01AtanIndex_exact : atIdx q11EdgeS002G028082P01AtanReduced = q11EdgeS002G028082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G028082P01AtanReduced = N3.frac (7461383196875000000) (79208826866267741303) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (79208826866267741303 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79208826866267741302 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7461383196875000000 : Int) * 8 < (1 : Int) * 79208826866267741303 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19517761291267741302 rfl
  have hBridge13 : q11EdgeS002G028082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G028082P01AtanIndex]
theorem q11EdgeS002G028082P01AtanRatio_exact : (q11EdgeS002G028082P01AtanReduced - (q11EdgeS002G028082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G028082P01AtanReduced * ((q11EdgeS002G028082P01AtanIndex : Rat) / 4)) = q11EdgeS002G028082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G028082P01AtanReduced = N3.frac (7461383196875000000) (79208826866267741303) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G028082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G028082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G028082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G028082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (79208826866267741303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79208826866267741303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7461383196875000000 : Int) * 1 - (0 : Int) * 79208826866267741303) * (79208826866267741303 : Int) = (7461383196875000000 : Int) * 79208826866267741303 * 1 := rfl
  have hBridge16 : (q11EdgeS002G028082P01AtanReduced - ((q11EdgeS002G028082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (7461383196875000000) (79208826866267741303) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (79208826866267741303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7461383196875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 79208826866267741303 * 1 := rfl
  have hBridge22 : (q11EdgeS002G028082P01AtanReduced * ((q11EdgeS002G028082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G028082P01AtanReduced * ((q11EdgeS002G028082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (79208826866267741303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79208826866267741303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7461383196875000000 : Int) * 1 * (79208826866267741303 : Int) = (7461383196875000000 : Int) * 79208826866267741303 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082P01AtanReduced - ((q11EdgeS002G028082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082P01AtanReduced * ((q11EdgeS002G028082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7461383196875000000) (79208826866267741303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G028082P01AtanRatio = N3.frac (7461383196875000000) (79208826866267741303) := rfl
  have hInt35 : (79208826866267741303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (79208826866267741303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7461383196875000000 : Int) * 79208826866267741303 = (7461383196875000000 : Int) * 79208826866267741303 := rfl
  have hBridge38 : ((q11EdgeS002G028082P01AtanReduced - ((q11EdgeS002G028082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082P01AtanReduced * ((q11EdgeS002G028082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G028082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G028082P01AtanDown_exact : rdn q11EdgeS002G028082P01AtanRatio = q11EdgeS002G028082P01AtanDown := by
  have hBridge1 : q11EdgeS002G028082P01AtanRatio = N3.frac (7461383196875000000) (79208826866267741303) := rfl
  have hInt2 : 0 < (79208826866267741303 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (103572769712 : Int) * 79208826866267741303 ≤ (7461383196875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78898535489990185264 rfl
  have hInt4 : (7461383196875000000 : Int) * 1099511627776 < ((103572769712 : Int)+1) * 79208826866267741303 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310291376277556038 rfl
  have hBridge5 : (rdn q11EdgeS002G028082P01AtanRatio) = N3.frac (103572769712) 1099511627776 := root129_rdn_cert (103572769712 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082P01AtanDown = N3.frac (6473298107) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103572769712 : Int) * 68719476736 = (6473298107 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G028082P01AtanRatio) = q11EdgeS002G028082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G028082P01AtanUp_exact : rup q11EdgeS002G028082P01AtanRatio = q11EdgeS002G028082P01AtanUp := by
  have hBridge1 : q11EdgeS002G028082P01AtanRatio = N3.frac (7461383196875000000) (79208826866267741303) := rfl
  have hInt2 : 0 < (79208826866267741303 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((103572769713 : Int)-1) * 79208826866267741303 < (7461383196875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78898535489990185263 rfl
  have hInt4 : (7461383196875000000 : Int) * 1099511627776 ≤ (103572769713 : Int) * 79208826866267741303 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 310291376277556039 rfl
  have hBridge5 : (rup q11EdgeS002G028082P01AtanRatio) = N3.frac (103572769713) 1099511627776 := root129_rup_cert (103572769713 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082P01AtanUp = N3.frac (103572769713) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103572769713 : Int) * 1099511627776 = (103572769713 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G028082P01AtanRatio) = q11EdgeS002G028082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G028082P01AtanH0 : Rat := ((8113757620941155703347818527633340544407226005184034667063783174043688556839934596133428109362283873833393757213 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS002G028082P01AtanH1 : Rat := ((571369405213272404785684591889901133981313505906799013308173632857615503042978607466549723 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS002G028082P01AtanH2 : Rat := ((72522019172230413848574486221644318785752577621474211842661667990893 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS002G028082P01AtanH3 : Rat := ((2192647321230706221803033004472082897488556239 : Rat) / (693 * 2 ^ 144))
def q11EdgeS002G028082P01AtanH4 : Rat := ((51568899016127289299615 : Rat) / (99 * 2 ^ 72))
def q11EdgeS002G028082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082P01AtanP1 : Rat := ((41903588382089783449 : Rat) / (1 * 2 ^ 72))
def q11EdgeS002G028082P01AtanP2 : Rat := ((1755910719295609875304832640103714335601 : Rat) / (1 * 2 ^ 144))
def q11EdgeS002G028082P01AtanP3 : Rat := ((73578960017062432914942484431467719109133199778343001267849 : Rat) / (1 * 2 ^ 216))
def q11EdgeS002G028082P01AtanP4 : Rat := ((3083222454137226058467403248896101249558399316276039949214954296689156856031201 : Rat) / (1 * 2 ^ 288))
def q11EdgeS002G028082P01AtanP5 : Rat := ((129198084608583016043269015980973601763850721632859973938426133590107037736898802636543259677392249 : Rat) / (1 * 2 ^ 360))
def q11EdgeS002G028082P01AtanP6 : Rat := ((5413863357192472138193599545544084777409997734941338274668393195065831228553802800997557033922662060544790021441086801 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS002G028082P01AtanH6_exact : hsum (-q11EdgeS002G028082P01AtanDown ^ 2) 6 0 = q11EdgeS002G028082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G028082P01AtanDown = N3.frac (6473298107) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6473298107 : Int) * (6473298107 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (41903588382089783449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P01AtanDown ^ 2) = (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) := pow_two q11EdgeS002G028082P01AtanDown
  have hBridge8 : (q11EdgeS002G028082P01AtanDown ^ 2) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P01AtanDown ^ 2)) = N3.frac (-41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G028082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G028082P01AtanH5_exact : hsum (-q11EdgeS002G028082P01AtanDown ^ 2) 5 1 = q11EdgeS002G028082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G028082P01AtanDown = N3.frac (6473298107) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6473298107 : Int) * (6473298107 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (41903588382089783449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P01AtanDown ^ 2) = (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) := pow_two q11EdgeS002G028082P01AtanDown
  have hBridge8 : (q11EdgeS002G028082P01AtanDown ^ 2) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P01AtanDown ^ 2)) = N3.frac (-41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-41903588382089783449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P01AtanDown ^ 2)) * q11EdgeS002G028082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082P01AtanDown ^ 2)) * q11EdgeS002G028082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082P01AtanDown ^ 2)) * q11EdgeS002G028082P01AtanH6)) = q11EdgeS002G028082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P01AtanDown ^ 2) 5 0 q11EdgeS002G028082P01AtanH6 q11EdgeS002G028082P01AtanH5 q11EdgeS002G028082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ed5e9e80d22245f9 : q11EdgeS002G028082P01AtanH4 = N3.frac (51568899016127289299615) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G028082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P01AtanH4_exact : hsum (-q11EdgeS002G028082P01AtanDown ^ 2) 4 2 = q11EdgeS002G028082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G028082P01AtanDown = N3.frac (6473298107) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6473298107 : Int) * (6473298107 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (41903588382089783449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P01AtanDown ^ 2) = (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) := pow_two q11EdgeS002G028082P01AtanDown
  have hBridge8 : (q11EdgeS002G028082P01AtanDown ^ 2) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P01AtanDown ^ 2)) = N3.frac (-41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P01AtanH4 = N3.frac (51568899016127289299615) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ed5e9e80d22245f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-41903588382089783449 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-41903588382089783449 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P01AtanDown ^ 2)) * q11EdgeS002G028082P01AtanH5) = N3.frac (-41903588382089783449) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-41903588382089783449 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51568899016127289299615 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082P01AtanDown ^ 2)) * q11EdgeS002G028082P01AtanH5)) = N3.frac (51568899016127289299615) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51568899016127289299615 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51568899016127289299615 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082P01AtanDown ^ 2)) * q11EdgeS002G028082P01AtanH5)) = q11EdgeS002G028082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P01AtanDown ^ 2) 4 1 q11EdgeS002G028082P01AtanH5 q11EdgeS002G028082P01AtanH4 q11EdgeS002G028082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b78c1601538d5c1e : q11EdgeS002G028082P01AtanH3 = N3.frac (2192647321230706221803033004472082897488556239) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G028082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P01AtanH3_exact : hsum (-q11EdgeS002G028082P01AtanDown ^ 2) 3 3 = q11EdgeS002G028082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G028082P01AtanDown = N3.frac (6473298107) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6473298107 : Int) * (6473298107 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (41903588382089783449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P01AtanDown ^ 2) = (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) := pow_two q11EdgeS002G028082P01AtanDown
  have hBridge8 : (q11EdgeS002G028082P01AtanDown ^ 2) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P01AtanDown ^ 2)) = N3.frac (-41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P01AtanH3 = N3.frac (2192647321230706221803033004472082897488556239) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_b78c1601538d5c1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P01AtanH4 = N3.frac (51568899016127289299615) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ed5e9e80d22245f9
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-41903588382089783449 : Int) * (51568899016127289299615 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-2160921917689352744143300645729270229072135 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P01AtanDown ^ 2)) * q11EdgeS002G028082P01AtanH4) = N3.frac (-2160921917689352744143300645729270229072135) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-2160921917689352744143300645729270229072135 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2192647321230706221803033004472082897488556239 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082P01AtanDown ^ 2)) * q11EdgeS002G028082P01AtanH4)) = N3.frac (2192647321230706221803033004472082897488556239) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2192647321230706221803033004472082897488556239 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2192647321230706221803033004472082897488556239 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082P01AtanDown ^ 2)) * q11EdgeS002G028082P01AtanH4)) = q11EdgeS002G028082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P01AtanDown ^ 2) 3 2 q11EdgeS002G028082P01AtanH4 q11EdgeS002G028082P01AtanH3 q11EdgeS002G028082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a69e53fce413876a : q11EdgeS002G028082P01AtanH2 = N3.frac (72522019172230413848574486221644318785752577621474211842661667990893) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G028082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P01AtanH2_exact : hsum (-q11EdgeS002G028082P01AtanDown ^ 2) 2 4 = q11EdgeS002G028082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G028082P01AtanDown = N3.frac (6473298107) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6473298107 : Int) * (6473298107 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (41903588382089783449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P01AtanDown ^ 2) = (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) := pow_two q11EdgeS002G028082P01AtanDown
  have hBridge8 : (q11EdgeS002G028082P01AtanDown ^ 2) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P01AtanDown ^ 2)) = N3.frac (-41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P01AtanH2 = N3.frac (72522019172230413848574486221644318785752577621474211842661667990893) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_a69e53fce413876a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P01AtanH3 = N3.frac (2192647321230706221803033004472082897488556239) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_b78c1601538d5c1e
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-41903588382089783449 : Int) * (2192647321230706221803033004472082897488556239 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-91879790815943306616541392627858162248344698221264451315167888311 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P01AtanDown ^ 2)) * q11EdgeS002G028082P01AtanH3) = N3.frac (-91879790815943306616541392627858162248344698221264451315167888311) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-91879790815943306616541392627858162248344698221264451315167888311 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72522019172230413848574486221644318785752577621474211842661667990893 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082P01AtanDown ^ 2)) * q11EdgeS002G028082P01AtanH3)) = N3.frac (72522019172230413848574486221644318785752577621474211842661667990893) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72522019172230413848574486221644318785752577621474211842661667990893 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72522019172230413848574486221644318785752577621474211842661667990893 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082P01AtanDown ^ 2)) * q11EdgeS002G028082P01AtanH3)) = q11EdgeS002G028082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P01AtanDown ^ 2) 2 3 q11EdgeS002G028082P01AtanH3 q11EdgeS002G028082P01AtanH2 q11EdgeS002G028082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_af30ebed590bfca0 : q11EdgeS002G028082P01AtanH1 = N3.frac (571369405213272404785684591889901133981313505906799013308173632857615503042978607466549723) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G028082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P01AtanH1_exact : hsum (-q11EdgeS002G028082P01AtanDown ^ 2) 1 5 = q11EdgeS002G028082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G028082P01AtanDown = N3.frac (6473298107) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6473298107 : Int) * (6473298107 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (41903588382089783449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P01AtanDown ^ 2) = (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) := pow_two q11EdgeS002G028082P01AtanDown
  have hBridge8 : (q11EdgeS002G028082P01AtanDown ^ 2) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P01AtanDown ^ 2)) = N3.frac (-41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P01AtanH1 = N3.frac (571369405213272404785684591889901133981313505906799013308173632857615503042978607466549723) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_af30ebed590bfca0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P01AtanH2 = N3.frac (72522019172230413848574486221644318785752577621474211842661667990893) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_a69e53fce413876a
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-41903588382089783449 : Int) * (72522019172230413848574486221644318785752577621474211842661667990893 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-3038932840031166903781904719676936334713348264137600335562260453983716006497441274129957 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P01AtanDown ^ 2)) * q11EdgeS002G028082P01AtanH2) = N3.frac (-3038932840031166903781904719676936334713348264137600335562260453983716006497441274129957) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-3038932840031166903781904719676936334713348264137600335562260453983716006497441274129957 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (571369405213272404785684591889901133981313505906799013308173632857615503042978607466549723 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082P01AtanDown ^ 2)) * q11EdgeS002G028082P01AtanH2)) = N3.frac (571369405213272404785684591889901133981313505906799013308173632857615503042978607466549723) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (571369405213272404785684591889901133981313505906799013308173632857615503042978607466549723 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (571369405213272404785684591889901133981313505906799013308173632857615503042978607466549723 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082P01AtanDown ^ 2)) * q11EdgeS002G028082P01AtanH2)) = q11EdgeS002G028082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P01AtanDown ^ 2) 1 4 q11EdgeS002G028082P01AtanH2 q11EdgeS002G028082P01AtanH1 q11EdgeS002G028082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a9f2f3fff9db6e0f : q11EdgeS002G028082P01AtanH0 = N3.frac (8113757620941155703347818527633340544407226005184034667063783174043688556839934596133428109362283873833393757213) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G028082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P01AtanH0_exact : hsum (-q11EdgeS002G028082P01AtanDown ^ 2) 0 6 = q11EdgeS002G028082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G028082P01AtanDown = N3.frac (6473298107) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6473298107 : Int) * (6473298107 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (41903588382089783449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P01AtanDown ^ 2) = (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) := pow_two q11EdgeS002G028082P01AtanDown
  have hBridge8 : (q11EdgeS002G028082P01AtanDown ^ 2) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P01AtanDown ^ 2)) = N3.frac (-41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P01AtanH0 = N3.frac (8113757620941155703347818527633340544407226005184034667063783174043688556839934596133428109362283873833393757213) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a9f2f3fff9db6e0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P01AtanH1 = N3.frac (571369405213272404785684591889901133981313505906799013308173632857615503042978607466549723) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_af30ebed590bfca0
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-41903588382089783449 : Int) * (571369405213272404785684591889901133981313505906799013308173632857615503042978607466549723 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-23942428370176431289231740241712255449514026783293684936980042315415715182183660468288920040939682172260934627 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P01AtanDown ^ 2)) * q11EdgeS002G028082P01AtanH1) = N3.frac (-23942428370176431289231740241712255449514026783293684936980042315415715182183660468288920040939682172260934627) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-23942428370176431289231740241712255449514026783293684936980042315415715182183660468288920040939682172260934627 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8113757620941155703347818527633340544407226005184034667063783174043688556839934596133428109362283873833393757213 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082P01AtanDown ^ 2)) * q11EdgeS002G028082P01AtanH1)) = N3.frac (8113757620941155703347818527633340544407226005184034667063783174043688556839934596133428109362283873833393757213) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8113757620941155703347818527633340544407226005184034667063783174043688556839934596133428109362283873833393757213 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8113757620941155703347818527633340544407226005184034667063783174043688556839934596133428109362283873833393757213 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082P01AtanDown ^ 2)) * q11EdgeS002G028082P01AtanH1)) = q11EdgeS002G028082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P01AtanDown ^ 2) 0 5 q11EdgeS002G028082P01AtanH1 q11EdgeS002G028082P01AtanH0 q11EdgeS002G028082P01AtanH1_exact hBridge33
theorem q11EdgeS002G028082P01AtanP0_exact : (q11EdgeS002G028082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G028082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G028082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0466ec90995fad28 : q11EdgeS002G028082P01AtanP1 = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G028082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P01AtanP1_exact : (q11EdgeS002G028082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G028082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G028082P01AtanP1 = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_0466ec90995fad28
  have hBridge2 : q11EdgeS002G028082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082P01AtanDown = N3.frac (6473298107) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6473298107 : Int) * (6473298107 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (41903588382089783449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P01AtanDown ^ 2) = (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) := pow_two q11EdgeS002G028082P01AtanDown
  have hBridge10 : (q11EdgeS002G028082P01AtanDown ^ 2) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (41903588382089783449 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (41903588382089783449 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P01AtanP0 * (q11EdgeS002G028082P01AtanDown ^ 2)) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41903588382089783449 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (41903588382089783449 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P01AtanP0 * (q11EdgeS002G028082P01AtanDown ^ 2)) = q11EdgeS002G028082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P01AtanDown ^ 2) 0 q11EdgeS002G028082P01AtanP0 q11EdgeS002G028082P01AtanP1 q11EdgeS002G028082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e9571e3f088177aa : q11EdgeS002G028082P01AtanP2 = N3.frac (1755910719295609875304832640103714335601) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G028082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P01AtanP2_exact : (q11EdgeS002G028082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G028082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G028082P01AtanP2 = N3.frac (1755910719295609875304832640103714335601) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_e9571e3f088177aa
  have hBridge2 : q11EdgeS002G028082P01AtanP1 = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_0466ec90995fad28
  have hBridge3 : q11EdgeS002G028082P01AtanDown = N3.frac (6473298107) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6473298107 : Int) * (6473298107 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (41903588382089783449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P01AtanDown ^ 2) = (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) := pow_two q11EdgeS002G028082P01AtanDown
  have hBridge10 : (q11EdgeS002G028082P01AtanDown ^ 2) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41903588382089783449 : Int) * (41903588382089783449 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (1755910719295609875304832640103714335601 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P01AtanP1 * (q11EdgeS002G028082P01AtanDown ^ 2)) = N3.frac (1755910719295609875304832640103714335601) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1755910719295609875304832640103714335601 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (1755910719295609875304832640103714335601 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P01AtanP1 * (q11EdgeS002G028082P01AtanDown ^ 2)) = q11EdgeS002G028082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P01AtanDown ^ 2) 1 q11EdgeS002G028082P01AtanP1 q11EdgeS002G028082P01AtanP2 q11EdgeS002G028082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4ae242040fe32f3f : q11EdgeS002G028082P01AtanP3 = N3.frac (73578960017062432914942484431467719109133199778343001267849) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G028082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P01AtanP3_exact : (q11EdgeS002G028082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G028082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G028082P01AtanP3 = N3.frac (73578960017062432914942484431467719109133199778343001267849) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_4ae242040fe32f3f
  have hBridge2 : q11EdgeS002G028082P01AtanP2 = N3.frac (1755910719295609875304832640103714335601) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_e9571e3f088177aa
  have hBridge3 : q11EdgeS002G028082P01AtanDown = N3.frac (6473298107) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6473298107 : Int) * (6473298107 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (41903588382089783449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P01AtanDown ^ 2) = (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) := pow_two q11EdgeS002G028082P01AtanDown
  have hBridge10 : (q11EdgeS002G028082P01AtanDown ^ 2) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1755910719295609875304832640103714335601 : Int) * (41903588382089783449 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (73578960017062432914942484431467719109133199778343001267849 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P01AtanP2 * (q11EdgeS002G028082P01AtanDown ^ 2)) = N3.frac (73578960017062432914942484431467719109133199778343001267849) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73578960017062432914942484431467719109133199778343001267849 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (73578960017062432914942484431467719109133199778343001267849 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P01AtanP2 * (q11EdgeS002G028082P01AtanDown ^ 2)) = q11EdgeS002G028082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P01AtanDown ^ 2) 2 q11EdgeS002G028082P01AtanP2 q11EdgeS002G028082P01AtanP3 q11EdgeS002G028082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_39035a19ffb47d9c : q11EdgeS002G028082P01AtanP4 = N3.frac (3083222454137226058467403248896101249558399316276039949214954296689156856031201) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G028082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P01AtanP4_exact : (q11EdgeS002G028082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G028082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G028082P01AtanP4 = N3.frac (3083222454137226058467403248896101249558399316276039949214954296689156856031201) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_39035a19ffb47d9c
  have hBridge2 : q11EdgeS002G028082P01AtanP3 = N3.frac (73578960017062432914942484431467719109133199778343001267849) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_4ae242040fe32f3f
  have hBridge3 : q11EdgeS002G028082P01AtanDown = N3.frac (6473298107) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6473298107 : Int) * (6473298107 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (41903588382089783449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P01AtanDown ^ 2) = (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) := pow_two q11EdgeS002G028082P01AtanDown
  have hBridge10 : (q11EdgeS002G028082P01AtanDown ^ 2) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73578960017062432914942484431467719109133199778343001267849 : Int) * (41903588382089783449 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (3083222454137226058467403248896101249558399316276039949214954296689156856031201 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P01AtanP3 * (q11EdgeS002G028082P01AtanDown ^ 2)) = N3.frac (3083222454137226058467403248896101249558399316276039949214954296689156856031201) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3083222454137226058467403248896101249558399316276039949214954296689156856031201 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (3083222454137226058467403248896101249558399316276039949214954296689156856031201 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P01AtanP3 * (q11EdgeS002G028082P01AtanDown ^ 2)) = q11EdgeS002G028082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P01AtanDown ^ 2) 3 q11EdgeS002G028082P01AtanP3 q11EdgeS002G028082P01AtanP4 q11EdgeS002G028082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_71dfbd10fc845c00 : q11EdgeS002G028082P01AtanP5 = N3.frac (129198084608583016043269015980973601763850721632859973938426133590107037736898802636543259677392249) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G028082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P01AtanP5_exact : (q11EdgeS002G028082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G028082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G028082P01AtanP5 = N3.frac (129198084608583016043269015980973601763850721632859973938426133590107037736898802636543259677392249) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_71dfbd10fc845c00
  have hBridge2 : q11EdgeS002G028082P01AtanP4 = N3.frac (3083222454137226058467403248896101249558399316276039949214954296689156856031201) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_39035a19ffb47d9c
  have hBridge3 : q11EdgeS002G028082P01AtanDown = N3.frac (6473298107) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6473298107 : Int) * (6473298107 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (41903588382089783449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P01AtanDown ^ 2) = (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) := pow_two q11EdgeS002G028082P01AtanDown
  have hBridge10 : (q11EdgeS002G028082P01AtanDown ^ 2) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3083222454137226058467403248896101249558399316276039949214954296689156856031201 : Int) * (41903588382089783449 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (129198084608583016043269015980973601763850721632859973938426133590107037736898802636543259677392249 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P01AtanP4 * (q11EdgeS002G028082P01AtanDown ^ 2)) = N3.frac (129198084608583016043269015980973601763850721632859973938426133590107037736898802636543259677392249) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129198084608583016043269015980973601763850721632859973938426133590107037736898802636543259677392249 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (129198084608583016043269015980973601763850721632859973938426133590107037736898802636543259677392249 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P01AtanP4 * (q11EdgeS002G028082P01AtanDown ^ 2)) = q11EdgeS002G028082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P01AtanDown ^ 2) 4 q11EdgeS002G028082P01AtanP4 q11EdgeS002G028082P01AtanP5 q11EdgeS002G028082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_78a5e86c9d7710d1 : q11EdgeS002G028082P01AtanP6 = N3.frac (5413863357192472138193599545544084777409997734941338274668393195065831228553802800997557033922662060544790021441086801) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS002G028082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P01AtanP6_exact : (q11EdgeS002G028082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G028082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G028082P01AtanP6 = N3.frac (5413863357192472138193599545544084777409997734941338274668393195065831228553802800997557033922662060544790021441086801) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_78a5e86c9d7710d1
  have hBridge2 : q11EdgeS002G028082P01AtanP5 = N3.frac (129198084608583016043269015980973601763850721632859973938426133590107037736898802636543259677392249) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_71dfbd10fc845c00
  have hBridge3 : q11EdgeS002G028082P01AtanDown = N3.frac (6473298107) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6473298107 : Int) * (6473298107 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (41903588382089783449 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P01AtanDown ^ 2) = (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanDown) := pow_two q11EdgeS002G028082P01AtanDown
  have hBridge10 : (q11EdgeS002G028082P01AtanDown ^ 2) = N3.frac (41903588382089783449) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129198084608583016043269015980973601763850721632859973938426133590107037736898802636543259677392249 : Int) * (41903588382089783449 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (5413863357192472138193599545544084777409997734941338274668393195065831228553802800997557033922662060544790021441086801 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P01AtanP5 * (q11EdgeS002G028082P01AtanDown ^ 2)) = N3.frac (5413863357192472138193599545544084777409997734941338274668393195065831228553802800997557033922662060544790021441086801) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5413863357192472138193599545544084777409997734941338274668393195065831228553802800997557033922662060544790021441086801 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (5413863357192472138193599545544084777409997734941338274668393195065831228553802800997557033922662060544790021441086801 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P01AtanP5 * (q11EdgeS002G028082P01AtanDown ^ 2)) = q11EdgeS002G028082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P01AtanDown ^ 2) 5 q11EdgeS002G028082P01AtanP5 q11EdgeS002G028082P01AtanP6 q11EdgeS002G028082P01AtanP5_exact hBridge19
def q11EdgeS002G028082P01AtanSeries : QI := ⟨((3224413105729261023058459241469611560407445883842987969203026073063395170915165427212800191839668272970340624151900221999027715570085330115721213 : Rat) / (45045 * 2 ^ 468)), ((3224413105760727615322729445721495831910067353227334909905176244936503274953517726111659292582141271821839926570238881162303955584188851731466243 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G028082P01AtanShifted : QI := ⟨((3224413105729261023058459241469611560407445883842987969203026073063395170915165427212800191839668272970340624151900221999027715570085330115721213 : Rat) / (45045 * 2 ^ 468)), ((3224413105760727615322729445721495831910067353227334909905176244936503274953517726111659292582141271821839926570238881162303955584188851731466243 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G028082P01AtanPositive : QI := ⟨((967070783215757034904111998691362618738766146560206591720625301327664244418812531255547948787772233808457930933909778581825405818114452843643912203100578899017 : Rat) / (859165191650390625 * 2 ^ 468)), ((967070783216357212524731285352681295873520551799237547779985410227892614966076156531456691011251325534176799293684083727720754212681538418861847055577591585719 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS002G028082P01AtanValue : QI := ⟨((50745024509 : Rat) / 34359738368), ((811920392145 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_aa1e4d121f4ed8f2 : q11EdgeS002G028082P01AtanSeries.lo = N3.frac (3224413105729261023058459241469611560407445883842987969203026073063395170915165427212800191839668272970340624151900221999027715570085330115721213) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G028082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a7acd7ad877aecf : q11EdgeS002G028082P01AtanSeries.hi = N3.frac (3224413105760727615322729445721495831910067353227334909905176244936503274953517726111659292582141271821839926570238881162303955584188851731466243) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G028082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P01AtanSeries_exact : atser q11EdgeS002G028082P01AtanRatio = q11EdgeS002G028082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G028082P01AtanRatio q11EdgeS002G028082P01AtanDown q11EdgeS002G028082P01AtanUp q11EdgeS002G028082P01AtanH0 q11EdgeS002G028082P01AtanP6 q11EdgeS002G028082P01AtanSeries
    q11EdgeS002G028082P01AtanDown_exact q11EdgeS002G028082P01AtanUp_exact q11EdgeS002G028082P01AtanH0_exact q11EdgeS002G028082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P01AtanDown = N3.frac (6473298107) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G028082P01AtanUp = N3.frac (103572769713) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G028082P01AtanH0 = N3.frac (8113757620941155703347818527633340544407226005184034667063783174043688556839934596133428109362283873833393757213) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a9f2f3fff9db6e0f
  have hBridge7 : q11EdgeS002G028082P01AtanP6 = N3.frac (5413863357192472138193599545544084777409997734941338274668393195065831228553802800997557033922662060544790021441086801) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_78a5e86c9d7710d1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (6473298107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6473298107 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G028082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6473298107 : Int) * (8113757620941155703347818527633340544407226005184034667063783174043688556839934596133428109362283873833393757213 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (52522771848295206772873687237508430536197645536478983796926362868795460670289510523154329699755461177682334641952530495791 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanH0) = N3.frac (52522771848295206772873687237508430536197645536478983796926362868795460670289510523154329699755461177682334641952530495791) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6473298107 : Int) * (5413863357192472138193599545544084777409997734941338274668393195065831228553802800997557033922662060544790021441086801 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (35045551421670694726818870337686584274655654700470052809457555722351327032178816019348783659316103100925308634507076600935985707 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanP6) = N3.frac (35045551421670694726818870337686584274655654700470052809457555722351327032178816019348783659316103100925308634507076600935985707) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (35045551421670694726818870337686584274655654700470052809457555722351327032178816019348783659316103100925308634507076600935985707 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (35045551421670694726818870337686584274655654700470052809457555722351327032178816019348783659316103100925308634507076600935985707 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanP6) / (13 : Rat)) = N3.frac (35045551421670694726818870337686584274655654700470052809457555722351327032178816019348783659316103100925308634507076600935985707) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((52522771848295206772873687237508430536197645536478983796926362868795460670289510523154329699755461177682334641952530495791 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (35045551421670694726818870337686584274655654700470052809457555722351327032178816019348783659316103100925308634507076600935985707 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3224413105729261023058459241469611560407445883842987969203026073063395170915165427212800191839668272970340624151900221999027715570085330115721213 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanH0) - ((q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanP6) / (13 : Rat))) = N3.frac (3224413105729261023058459241469611560407445883842987969203026073063395170915165427212800191839668272970340624151900221999027715570085330115721213) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((52522771848295206772873687237508430536197645536478983796926362868795460670289510523154329699755461177682334641952530495791 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (35045551421670694726818870337686584274655654700470052809457555722351327032178816019348783659316103100925308634507076600935985707 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3224413105729503888729811419384068415178886051872011332890100330529364711776321321909133191034682360041099684746389634387864849610929816496670723 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanH0) + ((q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanP6) / (13 : Rat))) = N3.frac (3224413105729503888729811419384068415178886051872011332890100330529364711776321321909133191034682360041099684746389634387864849610929816496670723) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((103572769713 : Int) * 68719476736 - (6473298107 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS002G028082P01AtanUp - q11EdgeS002G028082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3224413105729503888729811419384068415178886051872011332890100330529364711776321321909133191034682360041099684746389634387864849610929816496670723 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3224413105760727615322729445721495831910067353227334909905176244936503274953517726111659292582141271821839926570238881162303955584188851731466243 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanH0) + ((q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G028082P01AtanUp - q11EdgeS002G028082P01AtanDown)) = N3.frac (3224413105760727615322729445721495831910067353227334909905176244936503274953517726111659292582141271821839926570238881162303955584188851731466243) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G028082P01AtanSeries.lo = N3.frac (3224413105729261023058459241469611560407445883842987969203026073063395170915165427212800191839668272970340624151900221999027715570085330115721213) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aa1e4d121f4ed8f2
  have hBridge52 : q11EdgeS002G028082P01AtanSeries.hi = N3.frac (3224413105760727615322729445721495831910067353227334909905176244936503274953517726111659292582141271821839926570238881162303955584188851731466243) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5a7acd7ad877aecf
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3224413105729261023058459241469611560407445883842987969203026073063395170915165427212800191839668272970340624151900221999027715570085330115721213 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3224413105729261023058459241469611560407445883842987969203026073063395170915165427212800191839668272970340624151900221999027715570085330115721213 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanH0) - ((q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanP6) / (13 : Rat))) = q11EdgeS002G028082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3224413105760727615322729445721495831910067353227334909905176244936503274953517726111659292582141271821839926570238881162303955584188851731466243 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3224413105760727615322729445721495831910067353227334909905176244936503274953517726111659292582141271821839926570238881162303955584188851731466243 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanH0) + ((q11EdgeS002G028082P01AtanDown * q11EdgeS002G028082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G028082P01AtanUp - q11EdgeS002G028082P01AtanDown)) = q11EdgeS002G028082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2a7b07931f088fa5 : q11EdgeS002G028082P01AtanShifted.lo = N3.frac (3224413105729261023058459241469611560407445883842987969203026073063395170915165427212800191839668272970340624151900221999027715570085330115721213) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G028082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0812f7c346df4a23 : q11EdgeS002G028082P01AtanShifted.hi = N3.frac (3224413105760727615322729445721495831910067353227334909905176244936503274953517726111659292582141271821839926570238881162303955584188851731466243) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G028082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P01AtanShifted_exact : atanS q11EdgeS002G028082P01AtanReduced = q11EdgeS002G028082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G028082P01AtanReduced q11EdgeS002G028082P01AtanRatio q11EdgeS002G028082P01AtanIndex q11EdgeS002G028082P01AtanSeries q11EdgeS002G028082P01AtanShifted
    q11EdgeS002G028082P01AtanIndex_exact q11EdgeS002G028082P01AtanRatio_exact q11EdgeS002G028082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P01AtanSeries.lo = N3.frac (3224413105729261023058459241469611560407445883842987969203026073063395170915165427212800191839668272970340624151900221999027715570085330115721213) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aa1e4d121f4ed8f2
  have hBridge5 : q11EdgeS002G028082P01AtanSeries.hi = N3.frac (3224413105760727615322729445721495831910067353227334909905176244936503274953517726111659292582141271821839926570238881162303955584188851731466243) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5a7acd7ad877aecf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (3224413105729261023058459241469611560407445883842987969203026073063395170915165427212800191839668272970340624151900221999027715570085330115721213 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3224413105729261023058459241469611560407445883842987969203026073063395170915165427212800191839668272970340624151900221999027715570085330115721213 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G028082P01AtanSeries.lo) = N3.frac (3224413105729261023058459241469611560407445883842987969203026073063395170915165427212800191839668272970340624151900221999027715570085330115721213) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (3224413105760727615322729445721495831910067353227334909905176244936503274953517726111659292582141271821839926570238881162303955584188851731466243 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3224413105760727615322729445721495831910067353227334909905176244936503274953517726111659292582141271821839926570238881162303955584188851731466243 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G028082P01AtanSeries.hi) = N3.frac (3224413105760727615322729445721495831910067353227334909905176244936503274953517726111659292582141271821839926570238881162303955584188851731466243) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G028082P01AtanShifted.lo = N3.frac (3224413105729261023058459241469611560407445883842987969203026073063395170915165427212800191839668272970340624151900221999027715570085330115721213) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2a7b07931f088fa5
  have hBridge17 : q11EdgeS002G028082P01AtanShifted.hi = N3.frac (3224413105760727615322729445721495831910067353227334909905176244936503274953517726111659292582141271821839926570238881162303955584188851731466243) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0812f7c346df4a23
  have hInt18 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3224413105729261023058459241469611560407445883842987969203026073063395170915165427212800191839668272970340624151900221999027715570085330115721213 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3224413105729261023058459241469611560407445883842987969203026073063395170915165427212800191839668272970340624151900221999027715570085330115721213 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G028082P01AtanSeries.lo) = q11EdgeS002G028082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3224413105760727615322729445721495831910067353227334909905176244936503274953517726111659292582141271821839926570238881162303955584188851731466243 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3224413105760727615322729445721495831910067353227334909905176244936503274953517726111659292582141271821839926570238881162303955584188851731466243 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G028082P01AtanSeries.hi) = q11EdgeS002G028082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G028082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b04097e375f6f496 : q11EdgeS002G028082P01AtanPositive.lo = N3.frac (967070783215757034904111998691362618738766146560206591720625301327664244418812531255547948787772233808457930933909778581825405818114452843643912203100578899017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G028082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f4834faa5ad73a7 : q11EdgeS002G028082P01AtanPositive.hi = N3.frac (967070783216357212524731285352681295873520551799237547779985410227892614966076156531456691011251325534176799293684083727720754212681538418861847055577591585719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G028082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P01AtanPositive_exact : atanP q11EdgeS002G028082P01AtanMagnitude = q11EdgeS002G028082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G028082P01AtanMagnitude q11EdgeS002G028082P01AtanReduced q11EdgeS002G028082P01AtanShifted q11EdgeS002G028082P01AtanPositive
    q11EdgeS002G028082P01AtanReduced_exact q11EdgeS002G028082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P01AtanMagnitude = N3.frac (79208826866267741303) (7461383196875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7461383196875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7461383196874999999 rfl
  have hInt7 : (1 : Int) * 7461383196875000000 < (79208826866267741303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71747443669392741302 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G028082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G028082P01AtanShifted.lo = N3.frac (3224413105729261023058459241469611560407445883842987969203026073063395170915165427212800191839668272970340624151900221999027715570085330115721213) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2a7b07931f088fa5
  have hBridge24 : q11EdgeS002G028082P01AtanShifted.hi = N3.frac (3224413105760727615322729445721495831910067353227334909905176244936503274953517726111659292582141271821839926570238881162303955584188851731466243) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0812f7c346df4a23
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (3224413105760727615322729445721495831910067353227334909905176244936503274953517726111659292582141271821839926570238881162303955584188851731466243 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (967070783215757034904111998691362618738766146560206591720625301327664244418812531255547948787772233808457930933909778581825405818114452843643912203100578899017 : Int) * 100000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082P01AtanShifted.hi) = N3.frac (967070783215757034904111998691362618738766146560206591720625301327664244418812531255547948787772233808457930933909778581825405818114452843643912203100578899017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (3224413105729261023058459241469611560407445883842987969203026073063395170915165427212800191839668272970340624151900221999027715570085330115721213 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (967070783216357212524731285352681295873520551799237547779985410227892614966076156531456691011251325534176799293684083727720754212681538418861847055577591585719 : Int) * 200000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082P01AtanShifted.lo) = N3.frac (967070783216357212524731285352681295873520551799237547779985410227892614966076156531456691011251325534176799293684083727720754212681538418861847055577591585719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G028082P01AtanPositive.lo = N3.frac (967070783215757034904111998691362618738766146560206591720625301327664244418812531255547948787772233808457930933909778581825405818114452843643912203100578899017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b04097e375f6f496
  have hBridge46 : q11EdgeS002G028082P01AtanPositive.hi = N3.frac (967070783216357212524731285352681295873520551799237547779985410227892614966076156531456691011251325534176799293684083727720754212681538418861847055577591585719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7f4834faa5ad73a7
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (967070783215757034904111998691362618738766146560206591720625301327664244418812531255547948787772233808457930933909778581825405818114452843643912203100578899017 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (967070783215757034904111998691362618738766146560206591720625301327664244418812531255547948787772233808457930933909778581825405818114452843643912203100578899017 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082P01AtanShifted.hi) = q11EdgeS002G028082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (967070783216357212524731285352681295873520551799237547779985410227892614966076156531456691011251325534176799293684083727720754212681538418861847055577591585719 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (967070783216357212524731285352681295873520551799237547779985410227892614966076156531456691011251325534176799293684083727720754212681538418861847055577591585719 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082P01AtanShifted.lo) = q11EdgeS002G028082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G028082P01AtanValue_exact : atanI q11EdgeS002G028082P01AtanArgument = q11EdgeS002G028082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G028082P01AtanArgument q11EdgeS002G028082P01AtanMagnitude q11EdgeS002G028082P01AtanPositive q11EdgeS002G028082P01AtanValue
    q11EdgeS002G028082P01AtanMagnitude_exact q11EdgeS002G028082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P01AtanArgument = N3.frac (79208826866267741303) (7461383196875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7461383196875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7461383196874999999 rfl
  have hInt7 : (0 : Int) * 7461383196875000000 ≤ (79208826866267741303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79208826866267741303 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G028082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082P01AtanPositive.lo = N3.frac (967070783215757034904111998691362618738766146560206591720625301327664244418812531255547948787772233808457930933909778581825405818114452843643912203100578899017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b04097e375f6f496
  have hBridge10 : q11EdgeS002G028082P01AtanPositive.hi = N3.frac (967070783216357212524731285352681295873520551799237547779985410227892614966076156531456691011251325534176799293684083727720754212681538418861847055577591585719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7f4834faa5ad73a7
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1623840784288 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (967070783215757034904111998691362618738766146560206591720625301327664244418812531255547948787772233808457930933909778581825405818114452843643912203100578899017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 507352183095283290303728090494436756104235036299531600785247212228460120879923995074697163277362665923897970315713692390928702820543294108747819506099596296192 rfl
  have hInt13 : (967070783215757034904111998691362618738766146560206591720625301327664244418812531255547948787772233808457930933909778581825405818114452843643912203100578899017 : Int) * 1099511627776 < ((1623840784288 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 147456823622628957392157728031866528894960465543673239722347308213377813781436194049868354310666930289792985399371507309392619786675649481652180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS002G028082P01AtanPositive.lo) = N3.frac (1623840784288) 1099511627776 := root129_rdn_cert (1623840784288 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1623840784290 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (967070783216357212524731285352681295873520551799237547779985410227892614966076156531456691011251325534176799293684083727720754212681538418861847055577591585719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 512445448979209500774305383072941277458708400136890578128373570344546755927882085716409354936498943722316465543356170947691955853485186114470464283618725330943 rfl
  have hInt17 : (967070783216357212524731285352681295873520551799237547779985410227892614966076156531456691011251325534176799293684083727720754212681538418861847055577591585719 : Int) * 1099511627776 ≤ (1623840784290 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 142363557738702746921580435453362007540487101706314262379220950097291178733478103408156162651530652491374490171729028752629366753733757475929535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS002G028082P01AtanPositive.hi) = N3.frac (1623840784290) 1099511627776 := root129_rup_cert (1623840784290 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G028082P01AtanValue.lo = N3.frac (50745024509) (34359738368) := rfl
  have hBridge20 : q11EdgeS002G028082P01AtanValue.hi = N3.frac (811920392145) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1623840784288 : Int) * 34359738368 = (50745024509 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G028082P01AtanPositive.lo) = q11EdgeS002G028082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1623840784290 : Int) * 549755813888 = (811920392145 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G028082P01AtanPositive.hi) = q11EdgeS002G028082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G028082P01 : EV := ⟨⟨((-10826480815 : Rat) / 34359738368), ((-346447386077 : Rat) / 1099511627776)⟩, ⟨((387252746209 : Rat) / 549755813888), ((774505492419 : Rat) / 1099511627776)⟩, ⟨((50745024509 : Rat) / 34359738368), ((811920392145 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G028082P01AtU_exact : edge q11EdgeS002G028082P01U q11EdgeS002G028082Y = q11EdgeS002G028082P01 := by
  refine q11Edge082_exact q11EdgeS002G028082P01U q11EdgeS002G028082Y q11EdgeS002G028082P01LogArgument q11EdgeS002G028082P01AtanArgument q11EdgeS002G028082P01LogValue q11EdgeS002G028082P01AtanValue q11EdgeS002G028082P01
    q11EdgeS002G028082P01LogArgument_exact q11EdgeS002G028082P01AtanArgument_exact q11EdgeS002G028082P01LogValue_exact q11EdgeS002G028082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P01U = N3.frac (79208826866267741303) (39334273864684422500) := rfl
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
  have hInt18 : (0 : Int) * 39334273864684422500 ≤ (79208826866267741303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79208826866267741303 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G028082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15733709545873769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15733709545873768 rfl
  have hInt22 : (0 : Int) * 15733709545873769 ≤ (2984553278750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2984553278750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G028082P01LogValue.lo = N3.frac (387252746209) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G028082P01LogValue.hi = N3.frac (774505492419) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (387252746209 : Int) * (549755813888 : Int) = (387252746209 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P01LogValue.lo) = N3.frac (387252746209) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (774505492419 : Int) * (1099511627776 : Int) = (774505492419 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P01LogValue.hi) = N3.frac (774505492419) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G028082P01AtanValue.lo = N3.frac (50745024509) (34359738368) := rfl
  have hBridge37 : q11EdgeS002G028082P01AtanValue.hi = N3.frac (811920392145) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((387252746209 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-162503067679 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P01LogValue.lo) - (1 : Rat)) = N3.frac (-162503067679) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39334273864684422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21624245742173071871762759680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79208826866267741303 : Int) * (-162503067679 : Int) * (21624245742173071871762759680000 : Int) = (-12871677353023300247095872645737 : Int) * 39334273864684422500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P01LogValue.lo) - (1 : Rat))) = N3.frac (-12871677353023300247095872645737) (21624245742173071871762759680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (33787883972145424799629312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2984553278750000 : Int) * (50745024509 : Int) * (33787883972145424799629312 : Int) = (9465701829911566180234375 : Int) * 15733709545873769 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS002G028082Y * q11EdgeS002G028082P01AtanValue.lo) = N3.frac (9465701829911566180234375) (33787883972145424799629312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21624245742173071871762759680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (33787883972145424799629312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21624245742173071871762759680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-12871677353023300247095872645737 : Int) * 33787883972145424799629312 + (9465701829911566180234375 : Int) * 21624245742173071871762759680000) * (21624245742173071871762759680000 : Int) = (-6813628181879897891745872645737 : Int) * 21624245742173071871762759680000 * 33787883972145424799629312 := rfl
  have hBridge57 : ((q11EdgeS002G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P01AtanValue.lo)) = N3.frac (-6813628181879897891745872645737) (21624245742173071871762759680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((774505492419 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-325006135357 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P01LogValue.hi) - (1 : Rat)) = N3.frac (-325006135357) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39334273864684422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43248491484346143743525519360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (79208826866267741303 : Int) * (-325006135357 : Int) * (43248491484346143743525519360000 : Int) = (-25743354705967391667325477550171 : Int) * 39334273864684422500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P01LogValue.hi) - (1 : Rat))) = N3.frac (-25743354705967391667325477550171) (43248491484346143743525519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (540606143554326796794068992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2984553278750000 : Int) * (811920392145 : Int) * (540606143554326796794068992 : Int) = (151451229278771593463671875 : Int) * 15733709545873769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G028082Y * q11EdgeS002G028082P01AtanValue.hi) = N3.frac (151451229278771593463671875) (540606143554326796794068992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43248491484346143743525519360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (540606143554326796794068992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43248491484346143743525519360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-25743354705967391667325477550171 : Int) * 540606143554326796794068992 + (151451229278771593463671875 : Int) * 43248491484346143743525519360000) * (43248491484346143743525519360000 : Int) = (-13627256363665664190231727550171 : Int) * 43248491484346143743525519360000 * 540606143554326796794068992 := rfl
  have hBridge77 : ((q11EdgeS002G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P01AtanValue.hi)) = N3.frac (-13627256363665664190231727550171) (43248491484346143743525519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21624245742173071871762759680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-346447386080 : Int) * 21624245742173071871762759680000 ≤ (-6813628181879897891745872645737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8236450250005985779336597209088 rfl
  have hInt80 : (-6813628181879897891745872645737 : Int) * 1099511627776 < ((-346447386080 : Int)+1) * 21624245742173071871762759680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13387795492167086092426162470911 rfl
  have hBridge81 : (rdn ((q11EdgeS002G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P01AtanValue.lo))) = N3.frac (-346447386080) 1099511627776 := root129_rdn_cert (-346447386080 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43248491484346143743525519360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-346447386077 : Int)-1) * 43248491484346143743525519360000 < (-13627256363665664190231727550171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33474698861790141230322552930303 rfl
  have hInt84 : (-13627256363665664190231727550171 : Int) * 1099511627776 ≤ (-346447386077 : Int) * 43248491484346143743525519360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9773792622556002513202966429696 rfl
  have hBridge85 : (rup ((q11EdgeS002G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P01AtanValue.hi))) = N3.frac (-346447386077) 1099511627776 := root129_rup_cert (-346447386077 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G028082P01.g.lo = N3.frac (-10826480815) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-346447386080 : Int) * 34359738368 = (-10826480815 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P01AtanValue.lo))) = q11EdgeS002G028082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G028082P01.g.hi = N3.frac (-346447386077) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-346447386077 : Int) * 1099511627776 = (-346447386077 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P01AtanValue.hi))) = q11EdgeS002G028082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G028082P01.l.lo = N3.frac (387252746209) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (387252746209 : Int) * 549755813888 = (387252746209 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P01LogValue.lo) = q11EdgeS002G028082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G028082P01.l.hi = N3.frac (774505492419) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (774505492419 : Int) * 1099511627776 = (774505492419 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P01LogValue.hi) = q11EdgeS002G028082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G028082P01.a.lo = N3.frac (50745024509) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (50745024509 : Int) * 34359738368 = (50745024509 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS002G028082P01AtanValue.lo = q11EdgeS002G028082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G028082P01.a.hi = N3.frac (811920392145) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (811920392145 : Int) * 549755813888 = (811920392145 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G028082P01AtanValue.hi = q11EdgeS002G028082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G028082P01_exact : edge (q11EdgeS002G028082X - pinnedEdge 1) q11EdgeS002G028082Y = q11EdgeS002G028082P01 := by
  rw [q11EdgeS002G028082P01U_exact]
  exact q11EdgeS002G028082P01AtU_exact

end Li2Lean.P0.Q11Data
end
