/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G011.Coordinates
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
def q11EdgeS001G011082F03U : Rat := ((29558159840049649822029 : Rat) / 5007809373708773605000)
def q11EdgeS001G011082F03LogArgument : Rat := ((873889578813254838661026435335547511373676841 : Rat) / 25078154723405459334410359353144696025000000)
def q11EdgeS001G011082F03AtanArgument : Rat := ((29558159840049649822029 : Rat) / 452510423450000000000)
theorem q11EdgeS001G011082F03U_exact : q11EdgeS001G011082X + frequencyEdge 3 = q11EdgeS001G011082F03U := by
  have hBridge1 : q11EdgeS001G011082X = N3.frac (12030827032068942204529) (5007809373708773605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030827032068942204529 : Int) * 2 + (7 : Int) * 5007809373708773605000) * (5007809373708773605000 : Int) = (29558159840049649822029 : Int) * 5007809373708773605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G011082X + frequencyEdge 3) = N3.frac (29558159840049649822029) (5007809373708773605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G011082F03U = N3.frac (29558159840049649822029) (5007809373708773605000) := rfl
  have hInt9 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29558159840049649822029 : Int) * 5007809373708773605000 = (29558159840049649822029 : Int) * 5007809373708773605000 := rfl
  have hBridge12 : (q11EdgeS001G011082X + frequencyEdge 3) = q11EdgeS001G011082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G011082F03LogArgument_exact : q11EdgeS001G011082F03U ^ 2 + q11EdgeS001G011082Y ^ 2 = q11EdgeS001G011082F03LogArgument := by
  have hBridge1 : q11EdgeS001G011082F03U = N3.frac (29558159840049649822029) (5007809373708773605000) := rfl
  have hInt2 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29558159840049649822029 : Int) * (29558159840049649822029 : Int) * (25078154723405459334410359353144696025000000 : Int) = (873684813129923940351123935335547511373676841 : Int) * 5007809373708773605000 * 5007809373708773605000 := rfl
  have hBridge6 : (q11EdgeS001G011082F03U * q11EdgeS001G011082F03U) = N3.frac (873684813129923940351123935335547511373676841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F03U ^ 2) = (q11EdgeS001G011082F03U * q11EdgeS001G011082F03U) := pow_two q11EdgeS001G011082F03U
  have hBridge8 : (q11EdgeS001G011082F03U ^ 2) = N3.frac (873684813129923940351123935335547511373676841) (25078154723405459334410359353144696025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt10 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003126188936218373376414374125787841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (90502084690000000 : Int) * (90502084690000000 : Int) * (1003126188936218373376414374125787841 : Int) = (8190627333235932396100000000000000 : Int) * 1001561874741754721 * 1001561874741754721 := rfl
  have hBridge14 : (q11EdgeS001G011082Y * q11EdgeS001G011082Y) = N3.frac (8190627333235932396100000000000000) (1003126188936218373376414374125787841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G011082Y ^ 2) = (q11EdgeS001G011082Y * q11EdgeS001G011082Y) := pow_two q11EdgeS001G011082Y
  have hBridge16 : (q11EdgeS001G011082Y ^ 2) = N3.frac (8190627333235932396100000000000000) (1003126188936218373376414374125787841) := hBridge15.trans hBridge14
  have hInt17 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003126188936218373376414374125787841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((873684813129923940351123935335547511373676841 : Int) * 1003126188936218373376414374125787841 + (8190627333235932396100000000000000 : Int) * 25078154723405459334410359353144696025000000) * (25078154723405459334410359353144696025000000 : Int) = (873889578813254838661026435335547511373676841 : Int) * 25078154723405459334410359353144696025000000 * 1003126188936218373376414374125787841 := rfl
  have hBridge21 : ((q11EdgeS001G011082F03U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = N3.frac (873889578813254838661026435335547511373676841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G011082F03LogArgument = N3.frac (873889578813254838661026435335547511373676841) (25078154723405459334410359353144696025000000) := rfl
  have hInt23 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (873889578813254838661026435335547511373676841 : Int) * 25078154723405459334410359353144696025000000 = (873889578813254838661026435335547511373676841 : Int) * 25078154723405459334410359353144696025000000 := rfl
  have hBridge26 : ((q11EdgeS001G011082F03U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = q11EdgeS001G011082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G011082F03AtanArgument_exact : q11EdgeS001G011082F03U / q11EdgeS001G011082Y = q11EdgeS001G011082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G011082F03U = N3.frac (29558159840049649822029) (5007809373708773605000) := rfl
  have hBridge2 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (90502084690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29558159840049649822029 : Int) * 1001561874741754721 * (452510423450000000000 : Int) = (29558159840049649822029 : Int) * 5007809373708773605000 * (90502084690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G011082F03U / q11EdgeS001G011082Y) = N3.frac (29558159840049649822029) (452510423450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G011082F03AtanArgument = N3.frac (29558159840049649822029) (452510423450000000000) := rfl
  have hInt10 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29558159840049649822029 : Int) * 452510423450000000000 = (29558159840049649822029 : Int) * 452510423450000000000 := rfl
  have hBridge13 : (q11EdgeS001G011082F03U / q11EdgeS001G011082Y) = q11EdgeS001G011082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G011082F03LogK : Int := 5
def q11EdgeS001G011082F03LogDown : Rat := ((299330409491 : Rat) / 274877906944)
def q11EdgeS001G011082F03LogUp : Rat := ((1197321637965 : Rat) / 1099511627776)
def q11EdgeS001G011082F03LogY : Rat := ((24452502547 : Rat) / 574208316435)
theorem q11EdgeS001G011082F03LogK_exact : logRed q11EdgeS001G011082F03LogArgument = q11EdgeS001G011082F03LogK := by
  have hBridge1 : q11EdgeS001G011082F03LogArgument = N3.frac (873889578813254838661026435335547511373676841) (25078154723405459334410359353144696025000000) := rfl
  have hInt2 : (25078154723405459334410359353144696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12505821067805024295787281299173589505164761 : Int) * 873889578813254838661026435335547511373676841 + (-435785919107449000415038305006802086188861763 : Int) * 25078154723405459334410359353144696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G011082F03LogArgument.num = (873889578813254838661026435335547511373676841 : Int) ∧ q11EdgeS001G011082F03LogArgument.den = (25078154723405459334410359353144696025000000 : Nat) := N3.canonical hInt2 (12505821067805024295787281299173589505164761) (-435785919107449000415038305006802086188861763) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 873889578813254838661026435335547511373676841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (873889578813254838661026435335547511373676841 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 873889578813254838661026435335547511373676841 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25078154723405459334410359353144696025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25078154723405459334410359353144696025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25078154723405459334410359353144696025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (802500951148974698701131499300630272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (873889578813254838661026435335547511373676841 : Int) * 1 * (802500951148974698701131499300630272800000000 : Int) = (873889578813254838661026435335547511373676841 : Int) * 25078154723405459334410359353144696025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G011082F03LogArgument / pow2z (5 : Int)) = N3.frac (873889578813254838661026435335547511373676841) (802500951148974698701131499300630272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (802500951148974698701131499300630272800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802500951148974698701131499300630272799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (873889578813254838661026435335547511373676841 : Int) * 3 ≤ (4 : Int) * 802500951148974698701131499300630272800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 588335068156134278821446691195878557078969477 rfl
  have hBridge42 : (q11EdgeS001G011082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (802500951148974698701131499300630272800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802500951148974698701131499300630272799999999 rfl
  have hInt45 : (2 : Int) * 802500951148974698701131499300630272800000000 ≤ (873889578813254838661026435335547511373676841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016666834141815118580816307405381988521030523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G011082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G011082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G011082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 873889578813254838661026435335547511373676841 : Int) - (Nat.log2 25078154723405459334410359353144696025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G011082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G011082F03LogDown_exact : rdn (q11EdgeS001G011082F03LogArgument / pow2z q11EdgeS001G011082F03LogK) = q11EdgeS001G011082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G011082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G011082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F03LogArgument = N3.frac (873889578813254838661026435335547511373676841) (25078154723405459334410359353144696025000000) := rfl
  have hInt10 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802500951148974698701131499300630272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (873889578813254838661026435335547511373676841 : Int) * 1 * (802500951148974698701131499300630272800000000 : Int) = (873889578813254838661026435335547511373676841 : Int) * 25078154723405459334410359353144696025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F03LogArgument / pow2z q11EdgeS001G011082F03LogK) = N3.frac (873889578813254838661026435335547511373676841) (802500951148974698701131499300630272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802500951148974698701131499300630272800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1197321637964 : Int) * 802500951148974698701131499300630272800000000 ≤ (873889578813254838661026435335547511373676841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86535952861282163968890300197140666903535616 rfl
  have hInt18 : (873889578813254838661026435335547511373676841 : Int) * 1099511627776 < ((1197321637964 : Int)+1) * 802500951148974698701131499300630272800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 715964998287692534732241199103489605896464383 rfl
  have hBridge19 : (rdn (q11EdgeS001G011082F03LogArgument / pow2z q11EdgeS001G011082F03LogK)) = N3.frac (1197321637964) 1099511627776 := root129_rdn_cert (1197321637964 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082F03LogDown = N3.frac (299330409491) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197321637964 : Int) * 274877906944 = (299330409491 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G011082F03LogArgument / pow2z q11EdgeS001G011082F03LogK)) = q11EdgeS001G011082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082F03LogUp_exact : rup (q11EdgeS001G011082F03LogArgument / pow2z q11EdgeS001G011082F03LogK) = q11EdgeS001G011082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G011082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G011082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F03LogArgument = N3.frac (873889578813254838661026435335547511373676841) (25078154723405459334410359353144696025000000) := rfl
  have hInt10 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802500951148974698701131499300630272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (873889578813254838661026435335547511373676841 : Int) * 1 * (802500951148974698701131499300630272800000000 : Int) = (873889578813254838661026435335547511373676841 : Int) * 25078154723405459334410359353144696025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F03LogArgument / pow2z q11EdgeS001G011082F03LogK) = N3.frac (873889578813254838661026435335547511373676841) (802500951148974698701131499300630272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802500951148974698701131499300630272800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1197321637965 : Int)-1) * 802500951148974698701131499300630272800000000 < (873889578813254838661026435335547511373676841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86535952861282163968890300197140666903535615 rfl
  have hInt18 : (873889578813254838661026435335547511373676841 : Int) * 1099511627776 ≤ (1197321637965 : Int) * 802500951148974698701131499300630272800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 715964998287692534732241199103489605896464384 rfl
  have hBridge19 : (rup (q11EdgeS001G011082F03LogArgument / pow2z q11EdgeS001G011082F03LogK)) = N3.frac (1197321637965) 1099511627776 := root129_rup_cert (1197321637965 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082F03LogUp = N3.frac (1197321637965) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197321637965 : Int) * 1099511627776 = (1197321637965 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G011082F03LogArgument / pow2z q11EdgeS001G011082F03LogK)) = q11EdgeS001G011082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082F03LogY_exact : logCoordinate q11EdgeS001G011082F03LogDown = q11EdgeS001G011082F03LogY := by
  have hBridge1 : q11EdgeS001G011082F03LogDown = N3.frac (299330409491) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((299330409491 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (24452502547 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G011082F03LogDown - (1 : Rat)) = N3.frac (24452502547) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((299330409491 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (574208316435 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G011082F03LogDown + (1 : Rat)) = N3.frac (574208316435) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24452502547 : Int) * 274877906944 * (574208316435 : Int) = (24452502547 : Int) * 274877906944 * (574208316435 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G011082F03LogDown - (1 : Rat)) / (q11EdgeS001G011082F03LogDown + (1 : Rat))) = N3.frac (24452502547) (574208316435) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G011082F03LogDown = ((q11EdgeS001G011082F03LogDown - (1 : Rat)) / (q11EdgeS001G011082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G011082F03LogDown = N3.frac (24452502547) (574208316435) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G011082F03LogY = N3.frac (24452502547) (574208316435) := rfl
  have hInt23 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24452502547 : Int) * 574208316435 = (24452502547 : Int) * 574208316435 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G011082F03LogDown = q11EdgeS001G011082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G011082F03LogH0 : Rat := ((9097756296679205615147778388438599661322354591922245600857105926605957234816066650818865737553833278744318365706892796 : Rat) / 9092254166234055496172054923366920411220740488263545625344668884545572102310136612327515185588496459562089941220703125)
def q11EdgeS001G011082F03LogH1 : Rat := ((9202042968486075309663309935057969159642902205099644230646634171711820574441932664334359530319 : Rat) / 27576085129556457926249077346945815819057283634667667590096187547347854410936137171590292578125)
def q11EdgeS001G011082F03LogH2 : Rat := ((16748913264274832301050057053451001078077109881955147537257371368488416 : Rat) / 83636077167375715153530604646044273541224897810556313767793125353453125)
def q11EdgeS001G011082F03LogH3 : Rat := ((36288556465918838398478311229923706352012364999 : Rat) / 253661582892703196900208659478873822262053568125)
def q11EdgeS001G011082F03LogH4 : Rat := ((12229792664045748739348 : Rat) / 109905063554372363703075)
def q11EdgeS001G011082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082F03LogP1 : Rat := ((597924880811041487209 : Rat) / 329715190663117091109225)
def q11EdgeS001G011082F03LogP2 : Rat := ((357514163092898168486714013814186510609681 : Rat) / 108712106954015655814375139776660209540880100625)
def q11EdgeS001G011082F03LogP3 : Rat := ((213766613355580384777783368099622602375231836910661935553070329 : Rat) / 35844033071732449351513116276876117231953527633095563043339910865765625)
def q11EdgeS001G011082F03LogP4 : Rat := ((127816376812015390910151144246484560416441214559025993410325506378474191578330921761 : Rat) / 11818322198381339111249604577262492493881692986286143252898366091720509033258344502110125390625)
def q11EdgeS001G011082F03LogP5 : Rat := ((76424591871023469507388118569808455333495284792466965057824373972287448052554250956148807482993261255049 : Rat) / 3896680356957452355502309252871537319094603066398662410862000950519530900990058548140363650966498482669467117666015625)
def q11EdgeS001G011082F03LogP6 : Rat := ((45696164985514198132804426531493614576299407840042698836435240128955612650743137016632091463041786840852505302340018820168241 : Rat) / 1284794706847449568598473769489763861833664629893063195411291591289978504304956665880856554870673279679750089960509444696259286737617431640625)
theorem q11EdgeS001G011082F03LogH6_exact : hsum (q11EdgeS001G011082F03LogY ^ 2) 6 0 = q11EdgeS001G011082F03LogH6 := by
  have hBridge1 : q11EdgeS001G011082F03LogY = N3.frac (24452502547) (574208316435) := rfl
  have hInt2 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24452502547 : Int) * (24452502547 : Int) * (329715190663117091109225 : Int) = (597924880811041487209 : Int) * 574208316435 * 574208316435 := rfl
  have hBridge6 : (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) = N3.frac (597924880811041487209) (329715190663117091109225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F03LogY ^ 2) = (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) := pow_two q11EdgeS001G011082F03LogY
  have hBridge8 : (q11EdgeS001G011082F03LogY ^ 2) = N3.frac (597924880811041487209) (329715190663117091109225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G011082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G011082F03LogH5_exact : hsum (q11EdgeS001G011082F03LogY ^ 2) 5 1 = q11EdgeS001G011082F03LogH5 := by
  have hBridge1 : q11EdgeS001G011082F03LogY = N3.frac (24452502547) (574208316435) := rfl
  have hInt2 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24452502547 : Int) * (24452502547 : Int) * (329715190663117091109225 : Int) = (597924880811041487209 : Int) * 574208316435 * 574208316435 := rfl
  have hBridge6 : (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) = N3.frac (597924880811041487209) (329715190663117091109225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F03LogY ^ 2) = (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) := pow_two q11EdgeS001G011082F03LogY
  have hBridge8 : (q11EdgeS001G011082F03LogY ^ 2) = N3.frac (597924880811041487209) (329715190663117091109225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (597924880811041487209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 329715190663117091109225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G011082F03LogY ^ 2) * q11EdgeS001G011082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082F03LogY ^ 2) * q11EdgeS001G011082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082F03LogY ^ 2) * q11EdgeS001G011082F03LogH6)) = q11EdgeS001G011082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F03LogY ^ 2) 5 0 q11EdgeS001G011082F03LogH6 q11EdgeS001G011082F03LogH5 q11EdgeS001G011082F03LogH6_exact hBridge32
theorem q11EdgeS001G011082F03LogH4_exact : hsum (q11EdgeS001G011082F03LogY ^ 2) 4 2 = q11EdgeS001G011082F03LogH4 := by
  have hBridge1 : q11EdgeS001G011082F03LogY = N3.frac (24452502547) (574208316435) := rfl
  have hInt2 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24452502547 : Int) * (24452502547 : Int) * (329715190663117091109225 : Int) = (597924880811041487209 : Int) * 574208316435 * 574208316435 := rfl
  have hBridge6 : (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) = N3.frac (597924880811041487209) (329715190663117091109225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F03LogY ^ 2) = (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) := pow_two q11EdgeS001G011082F03LogY
  have hBridge8 : (q11EdgeS001G011082F03LogY ^ 2) = N3.frac (597924880811041487209) (329715190663117091109225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F03LogH4 = N3.frac (12229792664045748739348) (109905063554372363703075) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (597924880811041487209 : Int) * (1 : Int) * (329715190663117091109225 : Int) = (54356807346458317019 : Int) * 329715190663117091109225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G011082F03LogY ^ 2) * q11EdgeS001G011082F03LogH5) = N3.frac (54356807346458317019) (329715190663117091109225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109905063554372363703075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 329715190663117091109225 + (54356807346458317019 : Int) * 9) * (109905063554372363703075 : Int) = (12229792664045748739348 : Int) * 9 * 329715190663117091109225 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082F03LogY ^ 2) * q11EdgeS001G011082F03LogH5)) = N3.frac (12229792664045748739348) (109905063554372363703075) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109905063554372363703075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109905063554372363703075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12229792664045748739348 : Int) * 109905063554372363703075 = (12229792664045748739348 : Int) * 109905063554372363703075 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082F03LogY ^ 2) * q11EdgeS001G011082F03LogH5)) = q11EdgeS001G011082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F03LogY ^ 2) 4 1 q11EdgeS001G011082F03LogH5 q11EdgeS001G011082F03LogH4 q11EdgeS001G011082F03LogH5_exact hBridge32
theorem q11EdgeS001G011082F03LogH3_exact : hsum (q11EdgeS001G011082F03LogY ^ 2) 3 3 = q11EdgeS001G011082F03LogH3 := by
  have hBridge1 : q11EdgeS001G011082F03LogY = N3.frac (24452502547) (574208316435) := rfl
  have hInt2 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24452502547 : Int) * (24452502547 : Int) * (329715190663117091109225 : Int) = (597924880811041487209 : Int) * 574208316435 * 574208316435 := rfl
  have hBridge6 : (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) = N3.frac (597924880811041487209) (329715190663117091109225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F03LogY ^ 2) = (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) := pow_two q11EdgeS001G011082F03LogY
  have hBridge8 : (q11EdgeS001G011082F03LogY ^ 2) = N3.frac (597924880811041487209) (329715190663117091109225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F03LogH3 = N3.frac (36288556465918838398478311229923706352012364999) (253661582892703196900208659478873822262053568125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F03LogH4 = N3.frac (12229792664045748739348) (109905063554372363703075) := rfl
  have hInt19 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109905063554372363703075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36237368984671885271458379925553403180293366875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (597924880811041487209 : Int) * (12229792664045748739348 : Int) * (36237368984671885271458379925553403180293366875 : Int) = (7312497320993303859990186338614738816999732 : Int) * 329715190663117091109225 * 109905063554372363703075 := rfl
  have hBridge23 : ((q11EdgeS001G011082F03LogY ^ 2) * q11EdgeS001G011082F03LogH4) = N3.frac (7312497320993303859990186338614738816999732) (36237368984671885271458379925553403180293366875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36237368984671885271458379925553403180293366875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (253661582892703196900208659478873822262053568125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36237368984671885271458379925553403180293366875 + (7312497320993303859990186338614738816999732 : Int) * 7) * (253661582892703196900208659478873822262053568125 : Int) = (36288556465918838398478311229923706352012364999 : Int) * 7 * 36237368984671885271458379925553403180293366875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082F03LogY ^ 2) * q11EdgeS001G011082F03LogH4)) = N3.frac (36288556465918838398478311229923706352012364999) (253661582892703196900208659478873822262053568125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (253661582892703196900208659478873822262053568125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (253661582892703196900208659478873822262053568125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36288556465918838398478311229923706352012364999 : Int) * 253661582892703196900208659478873822262053568125 = (36288556465918838398478311229923706352012364999 : Int) * 253661582892703196900208659478873822262053568125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082F03LogY ^ 2) * q11EdgeS001G011082F03LogH4)) = q11EdgeS001G011082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F03LogY ^ 2) 3 2 q11EdgeS001G011082F03LogH4 q11EdgeS001G011082F03LogH3 q11EdgeS001G011082F03LogH4_exact hBridge32
theorem q11EdgeS001G011082F03LogH2_exact : hsum (q11EdgeS001G011082F03LogY ^ 2) 2 4 = q11EdgeS001G011082F03LogH2 := by
  have hBridge1 : q11EdgeS001G011082F03LogY = N3.frac (24452502547) (574208316435) := rfl
  have hInt2 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24452502547 : Int) * (24452502547 : Int) * (329715190663117091109225 : Int) = (597924880811041487209 : Int) * 574208316435 * 574208316435 := rfl
  have hBridge6 : (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) = N3.frac (597924880811041487209) (329715190663117091109225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F03LogY ^ 2) = (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) := pow_two q11EdgeS001G011082F03LogY
  have hBridge8 : (q11EdgeS001G011082F03LogY ^ 2) = N3.frac (597924880811041487209) (329715190663117091109225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F03LogH2 = N3.frac (16748913264274832301050057053451001078077109881955147537257371368488416) (83636077167375715153530604646044273541224897810556313767793125353453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F03LogH3 = N3.frac (36288556465918838398478311229923706352012364999) (253661582892703196900208659478873822262053568125) := rfl
  have hInt19 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (253661582892703196900208659478873822262053568125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83636077167375715153530604646044273541224897810556313767793125353453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (597924880811041487209 : Int) * (36288556465918838398478311229923706352012364999 : Int) * (83636077167375715153530604646044273541224897810556313767793125353453125 : Int) = (21697830799689270343936124242146369832130319843884783698746297797791 : Int) * 329715190663117091109225 * 253661582892703196900208659478873822262053568125 := rfl
  have hBridge23 : ((q11EdgeS001G011082F03LogY ^ 2) * q11EdgeS001G011082F03LogH3) = N3.frac (21697830799689270343936124242146369832130319843884783698746297797791) (83636077167375715153530604646044273541224897810556313767793125353453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83636077167375715153530604646044273541224897810556313767793125353453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83636077167375715153530604646044273541224897810556313767793125353453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83636077167375715153530604646044273541224897810556313767793125353453125 + (21697830799689270343936124242146369832130319843884783698746297797791 : Int) * 5) * (83636077167375715153530604646044273541224897810556313767793125353453125 : Int) = (16748913264274832301050057053451001078077109881955147537257371368488416 : Int) * 5 * 83636077167375715153530604646044273541224897810556313767793125353453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082F03LogY ^ 2) * q11EdgeS001G011082F03LogH3)) = N3.frac (16748913264274832301050057053451001078077109881955147537257371368488416) (83636077167375715153530604646044273541224897810556313767793125353453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83636077167375715153530604646044273541224897810556313767793125353453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83636077167375715153530604646044273541224897810556313767793125353453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16748913264274832301050057053451001078077109881955147537257371368488416 : Int) * 83636077167375715153530604646044273541224897810556313767793125353453125 = (16748913264274832301050057053451001078077109881955147537257371368488416 : Int) * 83636077167375715153530604646044273541224897810556313767793125353453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082F03LogY ^ 2) * q11EdgeS001G011082F03LogH3)) = q11EdgeS001G011082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F03LogY ^ 2) 2 3 q11EdgeS001G011082F03LogH3 q11EdgeS001G011082F03LogH2 q11EdgeS001G011082F03LogH3_exact hBridge32
theorem q11EdgeS001G011082F03LogH1_exact : hsum (q11EdgeS001G011082F03LogY ^ 2) 1 5 = q11EdgeS001G011082F03LogH1 := by
  have hBridge1 : q11EdgeS001G011082F03LogY = N3.frac (24452502547) (574208316435) := rfl
  have hInt2 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24452502547 : Int) * (24452502547 : Int) * (329715190663117091109225 : Int) = (597924880811041487209 : Int) * 574208316435 * 574208316435 := rfl
  have hBridge6 : (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) = N3.frac (597924880811041487209) (329715190663117091109225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F03LogY ^ 2) = (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) := pow_two q11EdgeS001G011082F03LogY
  have hBridge8 : (q11EdgeS001G011082F03LogY ^ 2) = N3.frac (597924880811041487209) (329715190663117091109225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F03LogH1 = N3.frac (9202042968486075309663309935057969159642902205099644230646634171711820574441932664334359530319) (27576085129556457926249077346945815819057283634667667590096187547347854410936137171590292578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F03LogH2 = N3.frac (16748913264274832301050057053451001078077109881955147537257371368488416) (83636077167375715153530604646044273541224897810556313767793125353453125) := rfl
  have hInt19 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83636077167375715153530604646044273541224897810556313767793125353453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27576085129556457926249077346945815819057283634667667590096187547347854410936137171590292578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (597924880811041487209 : Int) * (16748913264274832301050057053451001078077109881955147537257371368488416 : Int) * (27576085129556457926249077346945815819057283634667667590096187547347854410936137171590292578125 : Int) = (10014591967256000913617486076030553290474326877088367281238322595869104129886940470928670944 : Int) * 329715190663117091109225 * 83636077167375715153530604646044273541224897810556313767793125353453125 := rfl
  have hBridge23 : ((q11EdgeS001G011082F03LogY ^ 2) * q11EdgeS001G011082F03LogH2) = N3.frac (10014591967256000913617486076030553290474326877088367281238322595869104129886940470928670944) (27576085129556457926249077346945815819057283634667667590096187547347854410936137171590292578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27576085129556457926249077346945815819057283634667667590096187547347854410936137171590292578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27576085129556457926249077346945815819057283634667667590096187547347854410936137171590292578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27576085129556457926249077346945815819057283634667667590096187547347854410936137171590292578125 + (10014591967256000913617486076030553290474326877088367281238322595869104129886940470928670944 : Int) * 3) * (27576085129556457926249077346945815819057283634667667590096187547347854410936137171590292578125 : Int) = (9202042968486075309663309935057969159642902205099644230646634171711820574441932664334359530319 : Int) * 3 * 27576085129556457926249077346945815819057283634667667590096187547347854410936137171590292578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082F03LogY ^ 2) * q11EdgeS001G011082F03LogH2)) = N3.frac (9202042968486075309663309935057969159642902205099644230646634171711820574441932664334359530319) (27576085129556457926249077346945815819057283634667667590096187547347854410936137171590292578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27576085129556457926249077346945815819057283634667667590096187547347854410936137171590292578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27576085129556457926249077346945815819057283634667667590096187547347854410936137171590292578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9202042968486075309663309935057969159642902205099644230646634171711820574441932664334359530319 : Int) * 27576085129556457926249077346945815819057283634667667590096187547347854410936137171590292578125 = (9202042968486075309663309935057969159642902205099644230646634171711820574441932664334359530319 : Int) * 27576085129556457926249077346945815819057283634667667590096187547347854410936137171590292578125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082F03LogY ^ 2) * q11EdgeS001G011082F03LogH2)) = q11EdgeS001G011082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F03LogY ^ 2) 1 4 q11EdgeS001G011082F03LogH2 q11EdgeS001G011082F03LogH1 q11EdgeS001G011082F03LogH2_exact hBridge32
theorem q11EdgeS001G011082F03LogH0_exact : hsum (q11EdgeS001G011082F03LogY ^ 2) 0 6 = q11EdgeS001G011082F03LogH0 := by
  have hBridge1 : q11EdgeS001G011082F03LogY = N3.frac (24452502547) (574208316435) := rfl
  have hInt2 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24452502547 : Int) * (24452502547 : Int) * (329715190663117091109225 : Int) = (597924880811041487209 : Int) * 574208316435 * 574208316435 := rfl
  have hBridge6 : (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) = N3.frac (597924880811041487209) (329715190663117091109225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F03LogY ^ 2) = (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) := pow_two q11EdgeS001G011082F03LogY
  have hBridge8 : (q11EdgeS001G011082F03LogY ^ 2) = N3.frac (597924880811041487209) (329715190663117091109225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082F03LogH0 = N3.frac (9097756296679205615147778388438599661322354591922245600857105926605957234816066650818865737553833278744318365706892796) (9092254166234055496172054923366920411220740488263545625344668884545572102310136612327515185588496459562089941220703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082F03LogH1 = N3.frac (9202042968486075309663309935057969159642902205099644230646634171711820574441932664334359530319) (27576085129556457926249077346945815819057283634667667590096187547347854410936137171590292578125) := rfl
  have hInt19 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27576085129556457926249077346945815819057283634667667590096187547347854410936137171590292578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9092254166234055496172054923366920411220740488263545625344668884545572102310136612327515185588496459562089941220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (597924880811041487209 : Int) * (9202042968486075309663309935057969159642902205099644230646634171711820574441932664334359530319 : Int) * (9092254166234055496172054923366920411220740488263545625344668884545572102310136612327515185588496459562089941220703125 : Int) = (5502130445150118975723465071679250101614103658699975512437042060385132505930038491350551965336819182228424486189671 : Int) * 329715190663117091109225 * 27576085129556457926249077346945815819057283634667667590096187547347854410936137171590292578125 := rfl
  have hBridge23 : ((q11EdgeS001G011082F03LogY ^ 2) * q11EdgeS001G011082F03LogH1) = N3.frac (5502130445150118975723465071679250101614103658699975512437042060385132505930038491350551965336819182228424486189671) (9092254166234055496172054923366920411220740488263545625344668884545572102310136612327515185588496459562089941220703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9092254166234055496172054923366920411220740488263545625344668884545572102310136612327515185588496459562089941220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9092254166234055496172054923366920411220740488263545625344668884545572102310136612327515185588496459562089941220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9092254166234055496172054923366920411220740488263545625344668884545572102310136612327515185588496459562089941220703125 + (5502130445150118975723465071679250101614103658699975512437042060385132505930038491350551965336819182228424486189671 : Int) * 1) * (9092254166234055496172054923366920411220740488263545625344668884545572102310136612327515185588496459562089941220703125 : Int) = (9097756296679205615147778388438599661322354591922245600857105926605957234816066650818865737553833278744318365706892796 : Int) * 1 * 9092254166234055496172054923366920411220740488263545625344668884545572102310136612327515185588496459562089941220703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082F03LogY ^ 2) * q11EdgeS001G011082F03LogH1)) = N3.frac (9097756296679205615147778388438599661322354591922245600857105926605957234816066650818865737553833278744318365706892796) (9092254166234055496172054923366920411220740488263545625344668884545572102310136612327515185588496459562089941220703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9092254166234055496172054923366920411220740488263545625344668884545572102310136612327515185588496459562089941220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9092254166234055496172054923366920411220740488263545625344668884545572102310136612327515185588496459562089941220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9097756296679205615147778388438599661322354591922245600857105926605957234816066650818865737553833278744318365706892796 : Int) * 9092254166234055496172054923366920411220740488263545625344668884545572102310136612327515185588496459562089941220703125 = (9097756296679205615147778388438599661322354591922245600857105926605957234816066650818865737553833278744318365706892796 : Int) * 9092254166234055496172054923366920411220740488263545625344668884545572102310136612327515185588496459562089941220703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082F03LogY ^ 2) * q11EdgeS001G011082F03LogH1)) = q11EdgeS001G011082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082F03LogY ^ 2) 0 5 q11EdgeS001G011082F03LogH1 q11EdgeS001G011082F03LogH0 q11EdgeS001G011082F03LogH1_exact hBridge32
theorem q11EdgeS001G011082F03LogP0_exact : (q11EdgeS001G011082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G011082F03LogP0 := by
  have hBridge1 : q11EdgeS001G011082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G011082F03LogP1_exact : (q11EdgeS001G011082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G011082F03LogP1 := by
  have hBridge1 : q11EdgeS001G011082F03LogP1 = N3.frac (597924880811041487209) (329715190663117091109225) := rfl
  have hBridge2 : q11EdgeS001G011082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082F03LogY = N3.frac (24452502547) (574208316435) := rfl
  have hInt4 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24452502547 : Int) * (24452502547 : Int) * (329715190663117091109225 : Int) = (597924880811041487209 : Int) * 574208316435 * 574208316435 := rfl
  have hBridge8 : (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) = N3.frac (597924880811041487209) (329715190663117091109225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F03LogY ^ 2) = (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) := pow_two q11EdgeS001G011082F03LogY
  have hBridge10 : (q11EdgeS001G011082F03LogY ^ 2) = N3.frac (597924880811041487209) (329715190663117091109225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (597924880811041487209 : Int) * (329715190663117091109225 : Int) = (597924880811041487209 : Int) * 1 * 329715190663117091109225 := rfl
  have hBridge15 : (q11EdgeS001G011082F03LogP0 * (q11EdgeS001G011082F03LogY ^ 2)) = N3.frac (597924880811041487209) (329715190663117091109225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (597924880811041487209 : Int) * 329715190663117091109225 = (597924880811041487209 : Int) * 329715190663117091109225 := rfl
  have hBridge19 : (q11EdgeS001G011082F03LogP0 * (q11EdgeS001G011082F03LogY ^ 2)) = q11EdgeS001G011082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F03LogY ^ 2) 0 q11EdgeS001G011082F03LogP0 q11EdgeS001G011082F03LogP1 q11EdgeS001G011082F03LogP0_exact hBridge19
theorem q11EdgeS001G011082F03LogP2_exact : (q11EdgeS001G011082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G011082F03LogP2 := by
  have hBridge1 : q11EdgeS001G011082F03LogP2 = N3.frac (357514163092898168486714013814186510609681) (108712106954015655814375139776660209540880100625) := rfl
  have hBridge2 : q11EdgeS001G011082F03LogP1 = N3.frac (597924880811041487209) (329715190663117091109225) := rfl
  have hBridge3 : q11EdgeS001G011082F03LogY = N3.frac (24452502547) (574208316435) := rfl
  have hInt4 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24452502547 : Int) * (24452502547 : Int) * (329715190663117091109225 : Int) = (597924880811041487209 : Int) * 574208316435 * 574208316435 := rfl
  have hBridge8 : (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) = N3.frac (597924880811041487209) (329715190663117091109225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F03LogY ^ 2) = (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) := pow_two q11EdgeS001G011082F03LogY
  have hBridge10 : (q11EdgeS001G011082F03LogY ^ 2) = N3.frac (597924880811041487209) (329715190663117091109225) := hBridge9.trans hBridge8
  have hInt11 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108712106954015655814375139776660209540880100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (597924880811041487209 : Int) * (597924880811041487209 : Int) * (108712106954015655814375139776660209540880100625 : Int) = (357514163092898168486714013814186510609681 : Int) * 329715190663117091109225 * 329715190663117091109225 := rfl
  have hBridge15 : (q11EdgeS001G011082F03LogP1 * (q11EdgeS001G011082F03LogY ^ 2)) = N3.frac (357514163092898168486714013814186510609681) (108712106954015655814375139776660209540880100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108712106954015655814375139776660209540880100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108712106954015655814375139776660209540880100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (357514163092898168486714013814186510609681 : Int) * 108712106954015655814375139776660209540880100625 = (357514163092898168486714013814186510609681 : Int) * 108712106954015655814375139776660209540880100625 := rfl
  have hBridge19 : (q11EdgeS001G011082F03LogP1 * (q11EdgeS001G011082F03LogY ^ 2)) = q11EdgeS001G011082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F03LogY ^ 2) 1 q11EdgeS001G011082F03LogP1 q11EdgeS001G011082F03LogP2 q11EdgeS001G011082F03LogP1_exact hBridge19
theorem q11EdgeS001G011082F03LogP3_exact : (q11EdgeS001G011082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G011082F03LogP3 := by
  have hBridge1 : q11EdgeS001G011082F03LogP3 = N3.frac (213766613355580384777783368099622602375231836910661935553070329) (35844033071732449351513116276876117231953527633095563043339910865765625) := rfl
  have hBridge2 : q11EdgeS001G011082F03LogP2 = N3.frac (357514163092898168486714013814186510609681) (108712106954015655814375139776660209540880100625) := rfl
  have hBridge3 : q11EdgeS001G011082F03LogY = N3.frac (24452502547) (574208316435) := rfl
  have hInt4 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24452502547 : Int) * (24452502547 : Int) * (329715190663117091109225 : Int) = (597924880811041487209 : Int) * 574208316435 * 574208316435 := rfl
  have hBridge8 : (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) = N3.frac (597924880811041487209) (329715190663117091109225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F03LogY ^ 2) = (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) := pow_two q11EdgeS001G011082F03LogY
  have hBridge10 : (q11EdgeS001G011082F03LogY ^ 2) = N3.frac (597924880811041487209) (329715190663117091109225) := hBridge9.trans hBridge8
  have hInt11 : (108712106954015655814375139776660209540880100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35844033071732449351513116276876117231953527633095563043339910865765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (357514163092898168486714013814186510609681 : Int) * (597924880811041487209 : Int) * (35844033071732449351513116276876117231953527633095563043339910865765625 : Int) = (213766613355580384777783368099622602375231836910661935553070329 : Int) * 108712106954015655814375139776660209540880100625 * 329715190663117091109225 := rfl
  have hBridge15 : (q11EdgeS001G011082F03LogP2 * (q11EdgeS001G011082F03LogY ^ 2)) = N3.frac (213766613355580384777783368099622602375231836910661935553070329) (35844033071732449351513116276876117231953527633095563043339910865765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35844033071732449351513116276876117231953527633095563043339910865765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35844033071732449351513116276876117231953527633095563043339910865765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (213766613355580384777783368099622602375231836910661935553070329 : Int) * 35844033071732449351513116276876117231953527633095563043339910865765625 = (213766613355580384777783368099622602375231836910661935553070329 : Int) * 35844033071732449351513116276876117231953527633095563043339910865765625 := rfl
  have hBridge19 : (q11EdgeS001G011082F03LogP2 * (q11EdgeS001G011082F03LogY ^ 2)) = q11EdgeS001G011082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F03LogY ^ 2) 2 q11EdgeS001G011082F03LogP2 q11EdgeS001G011082F03LogP3 q11EdgeS001G011082F03LogP2_exact hBridge19
theorem q11EdgeS001G011082F03LogP4_exact : (q11EdgeS001G011082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G011082F03LogP4 := by
  have hBridge1 : q11EdgeS001G011082F03LogP4 = N3.frac (127816376812015390910151144246484560416441214559025993410325506378474191578330921761) (11818322198381339111249604577262492493881692986286143252898366091720509033258344502110125390625) := rfl
  have hBridge2 : q11EdgeS001G011082F03LogP3 = N3.frac (213766613355580384777783368099622602375231836910661935553070329) (35844033071732449351513116276876117231953527633095563043339910865765625) := rfl
  have hBridge3 : q11EdgeS001G011082F03LogY = N3.frac (24452502547) (574208316435) := rfl
  have hInt4 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24452502547 : Int) * (24452502547 : Int) * (329715190663117091109225 : Int) = (597924880811041487209 : Int) * 574208316435 * 574208316435 := rfl
  have hBridge8 : (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) = N3.frac (597924880811041487209) (329715190663117091109225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F03LogY ^ 2) = (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) := pow_two q11EdgeS001G011082F03LogY
  have hBridge10 : (q11EdgeS001G011082F03LogY ^ 2) = N3.frac (597924880811041487209) (329715190663117091109225) := hBridge9.trans hBridge8
  have hInt11 : (35844033071732449351513116276876117231953527633095563043339910865765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11818322198381339111249604577262492493881692986286143252898366091720509033258344502110125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213766613355580384777783368099622602375231836910661935553070329 : Int) * (597924880811041487209 : Int) * (11818322198381339111249604577262492493881692986286143252898366091720509033258344502110125390625 : Int) = (127816376812015390910151144246484560416441214559025993410325506378474191578330921761 : Int) * 35844033071732449351513116276876117231953527633095563043339910865765625 * 329715190663117091109225 := rfl
  have hBridge15 : (q11EdgeS001G011082F03LogP3 * (q11EdgeS001G011082F03LogY ^ 2)) = N3.frac (127816376812015390910151144246484560416441214559025993410325506378474191578330921761) (11818322198381339111249604577262492493881692986286143252898366091720509033258344502110125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11818322198381339111249604577262492493881692986286143252898366091720509033258344502110125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11818322198381339111249604577262492493881692986286143252898366091720509033258344502110125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127816376812015390910151144246484560416441214559025993410325506378474191578330921761 : Int) * 11818322198381339111249604577262492493881692986286143252898366091720509033258344502110125390625 = (127816376812015390910151144246484560416441214559025993410325506378474191578330921761 : Int) * 11818322198381339111249604577262492493881692986286143252898366091720509033258344502110125390625 := rfl
  have hBridge19 : (q11EdgeS001G011082F03LogP3 * (q11EdgeS001G011082F03LogY ^ 2)) = q11EdgeS001G011082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F03LogY ^ 2) 3 q11EdgeS001G011082F03LogP3 q11EdgeS001G011082F03LogP4 q11EdgeS001G011082F03LogP3_exact hBridge19
theorem q11EdgeS001G011082F03LogP5_exact : (q11EdgeS001G011082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G011082F03LogP5 := by
  have hBridge1 : q11EdgeS001G011082F03LogP5 = N3.frac (76424591871023469507388118569808455333495284792466965057824373972287448052554250956148807482993261255049) (3896680356957452355502309252871537319094603066398662410862000950519530900990058548140363650966498482669467117666015625) := rfl
  have hBridge2 : q11EdgeS001G011082F03LogP4 = N3.frac (127816376812015390910151144246484560416441214559025993410325506378474191578330921761) (11818322198381339111249604577262492493881692986286143252898366091720509033258344502110125390625) := rfl
  have hBridge3 : q11EdgeS001G011082F03LogY = N3.frac (24452502547) (574208316435) := rfl
  have hInt4 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24452502547 : Int) * (24452502547 : Int) * (329715190663117091109225 : Int) = (597924880811041487209 : Int) * 574208316435 * 574208316435 := rfl
  have hBridge8 : (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) = N3.frac (597924880811041487209) (329715190663117091109225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F03LogY ^ 2) = (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) := pow_two q11EdgeS001G011082F03LogY
  have hBridge10 : (q11EdgeS001G011082F03LogY ^ 2) = N3.frac (597924880811041487209) (329715190663117091109225) := hBridge9.trans hBridge8
  have hInt11 : (11818322198381339111249604577262492493881692986286143252898366091720509033258344502110125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3896680356957452355502309252871537319094603066398662410862000950519530900990058548140363650966498482669467117666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127816376812015390910151144246484560416441214559025993410325506378474191578330921761 : Int) * (597924880811041487209 : Int) * (3896680356957452355502309252871537319094603066398662410862000950519530900990058548140363650966498482669467117666015625 : Int) = (76424591871023469507388118569808455333495284792466965057824373972287448052554250956148807482993261255049 : Int) * 11818322198381339111249604577262492493881692986286143252898366091720509033258344502110125390625 * 329715190663117091109225 := rfl
  have hBridge15 : (q11EdgeS001G011082F03LogP4 * (q11EdgeS001G011082F03LogY ^ 2)) = N3.frac (76424591871023469507388118569808455333495284792466965057824373972287448052554250956148807482993261255049) (3896680356957452355502309252871537319094603066398662410862000950519530900990058548140363650966498482669467117666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3896680356957452355502309252871537319094603066398662410862000950519530900990058548140363650966498482669467117666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3896680356957452355502309252871537319094603066398662410862000950519530900990058548140363650966498482669467117666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76424591871023469507388118569808455333495284792466965057824373972287448052554250956148807482993261255049 : Int) * 3896680356957452355502309252871537319094603066398662410862000950519530900990058548140363650966498482669467117666015625 = (76424591871023469507388118569808455333495284792466965057824373972287448052554250956148807482993261255049 : Int) * 3896680356957452355502309252871537319094603066398662410862000950519530900990058548140363650966498482669467117666015625 := rfl
  have hBridge19 : (q11EdgeS001G011082F03LogP4 * (q11EdgeS001G011082F03LogY ^ 2)) = q11EdgeS001G011082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F03LogY ^ 2) 4 q11EdgeS001G011082F03LogP4 q11EdgeS001G011082F03LogP5 q11EdgeS001G011082F03LogP4_exact hBridge19
theorem q11EdgeS001G011082F03LogP6_exact : (q11EdgeS001G011082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G011082F03LogP6 := by
  have hBridge1 : q11EdgeS001G011082F03LogP6 = N3.frac (45696164985514198132804426531493614576299407840042698836435240128955612650743137016632091463041786840852505302340018820168241) (1284794706847449568598473769489763861833664629893063195411291591289978504304956665880856554870673279679750089960509444696259286737617431640625) := rfl
  have hBridge2 : q11EdgeS001G011082F03LogP5 = N3.frac (76424591871023469507388118569808455333495284792466965057824373972287448052554250956148807482993261255049) (3896680356957452355502309252871537319094603066398662410862000950519530900990058548140363650966498482669467117666015625) := rfl
  have hBridge3 : q11EdgeS001G011082F03LogY = N3.frac (24452502547) (574208316435) := rfl
  have hInt4 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24452502547 : Int) * (24452502547 : Int) * (329715190663117091109225 : Int) = (597924880811041487209 : Int) * 574208316435 * 574208316435 := rfl
  have hBridge8 : (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) = N3.frac (597924880811041487209) (329715190663117091109225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F03LogY ^ 2) = (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) := pow_two q11EdgeS001G011082F03LogY
  have hBridge10 : (q11EdgeS001G011082F03LogY ^ 2) = N3.frac (597924880811041487209) (329715190663117091109225) := hBridge9.trans hBridge8
  have hInt11 : (3896680356957452355502309252871537319094603066398662410862000950519530900990058548140363650966498482669467117666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1284794706847449568598473769489763861833664629893063195411291591289978504304956665880856554870673279679750089960509444696259286737617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76424591871023469507388118569808455333495284792466965057824373972287448052554250956148807482993261255049 : Int) * (597924880811041487209 : Int) * (1284794706847449568598473769489763861833664629893063195411291591289978504304956665880856554870673279679750089960509444696259286737617431640625 : Int) = (45696164985514198132804426531493614576299407840042698836435240128955612650743137016632091463041786840852505302340018820168241 : Int) * 3896680356957452355502309252871537319094603066398662410862000950519530900990058548140363650966498482669467117666015625 * 329715190663117091109225 := rfl
  have hBridge15 : (q11EdgeS001G011082F03LogP5 * (q11EdgeS001G011082F03LogY ^ 2)) = N3.frac (45696164985514198132804426531493614576299407840042698836435240128955612650743137016632091463041786840852505302340018820168241) (1284794706847449568598473769489763861833664629893063195411291591289978504304956665880856554870673279679750089960509444696259286737617431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1284794706847449568598473769489763861833664629893063195411291591289978504304956665880856554870673279679750089960509444696259286737617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1284794706847449568598473769489763861833664629893063195411291591289978504304956665880856554870673279679750089960509444696259286737617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45696164985514198132804426531493614576299407840042698836435240128955612650743137016632091463041786840852505302340018820168241 : Int) * 1284794706847449568598473769489763861833664629893063195411291591289978504304956665880856554870673279679750089960509444696259286737617431640625 = (45696164985514198132804426531493614576299407840042698836435240128955612650743137016632091463041786840852505302340018820168241 : Int) * 1284794706847449568598473769489763861833664629893063195411291591289978504304956665880856554870673279679750089960509444696259286737617431640625 := rfl
  have hBridge19 : (q11EdgeS001G011082F03LogP5 * (q11EdgeS001G011082F03LogY ^ 2)) = q11EdgeS001G011082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F03LogY ^ 2) 5 q11EdgeS001G011082F03LogP5 q11EdgeS001G011082F03LogP6 q11EdgeS001G011082F03LogP5_exact hBridge19
def q11EdgeS001G011082F03LogPositive : QI := ⟨((1952159195257 : Rat) / 549755813888), ((3904318390515 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G011082F03LogPositive_exact : logPos q11EdgeS001G011082F03LogArgument q11EdgeS001G011082F03LogK = q11EdgeS001G011082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G011082F03LogArgument q11EdgeS001G011082F03LogK q11EdgeS001G011082F03LogDown q11EdgeS001G011082F03LogUp q11EdgeS001G011082F03LogY q11EdgeS001G011082F03LogH0 q11EdgeS001G011082F03LogP6 q11EdgeS001G011082F03LogPositive
    q11EdgeS001G011082F03LogDown_exact q11EdgeS001G011082F03LogUp_exact q11EdgeS001G011082F03LogY_exact q11EdgeS001G011082F03LogH0_exact q11EdgeS001G011082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F03LogDown = N3.frac (299330409491) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G011082F03LogUp = N3.frac (1197321637965) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G011082F03LogY = N3.frac (24452502547) (574208316435) := rfl
  have hBridge7 : q11EdgeS001G011082F03LogH0 = N3.frac (9097756296679205615147778388438599661322354591922245600857105926605957234816066650818865737553833278744318365706892796) (9092254166234055496172054923366920411220740488263545625344668884545572102310136612327515185588496459562089941220703125) := rfl
  have hBridge8 : q11EdgeS001G011082F03LogP6 = N3.frac (45696164985514198132804426531493614576299407840042698836435240128955612650743137016632091463041786840852505302340018820168241) (1284794706847449568598473769489763861833664629893063195411291591289978504304956665880856554870673279679750089960509444696259286737617431640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (299330409491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299330409490 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G011082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (574208316435 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574208316434 rfl
  have hInt15 : (0 : Int) * 574208316435 ≤ (24452502547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24452502547 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G011082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9092254166234055496172054923366920411220740488263545625344668884545572102310136612327515185588496459562089941220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5220847957392371630619314244640872311097699278919850410112971586797442346901407118399436761543667126748105722498388050173193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24452502547 : Int) * (9097756296679205615147778388438599661322354591922245600857105926605957234816066650818865737553833278744318365706892796 : Int) * (5220847957392371630619314244640872311097699278919850410112971586797442346901407118399436761543667126748105722498388050173193359375 : Int) = (222462909016533562946337752824686413571598213047015856180917928053380964349712946855670074083186141798108805799226673549645951412 : Int) * 574208316435 * 9092254166234055496172054923366920411220740488263545625344668884545572102310136612327515185588496459562089941220703125 := rfl
  have hBridge21 : (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogH0) = N3.frac (222462909016533562946337752824686413571598213047015856180917928053380964349712946855670074083186141798108805799226673549645951412) (5220847957392371630619314244640872311097699278919850410112971586797442346901407118399436761543667126748105722498388050173193359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5220847957392371630619314244640872311097699278919850410112971586797442346901407118399436761543667126748105722498388050173193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5220847957392371630619314244640872311097699278919850410112971586797442346901407118399436761543667126748105722498388050173193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (222462909016533562946337752824686413571598213047015856180917928053380964349712946855670074083186141798108805799226673549645951412 : Int) * (5220847957392371630619314244640872311097699278919850410112971586797442346901407118399436761543667126748105722498388050173193359375 : Int) = (444925818033067125892675505649372827143196426094031712361835856106761928699425893711340148166372283596217611598453347099291902824 : Int) * 1 * 5220847957392371630619314244640872311097699278919850410112971586797442346901407118399436761543667126748105722498388050173193359375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogH0)) = N3.frac (444925818033067125892675505649372827143196426094031712361835856106761928699425893711340148166372283596217611598453347099291902824) (5220847957392371630619314244640872311097699278919850410112971586797442346901407118399436761543667126748105722498388050173193359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1284794706847449568598473769489763861833664629893063195411291591289978504304956665880856554870673279679750089960509444696259286737617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (737739805583473383158496665689225576069212519137303191522179162023490666844288566941077448668023503079849195117763923873955784979841229005471981201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24452502547 : Int) * (45696164985514198132804426531493614576299407840042698836435240128955612650743137016632091463041786840852505302340018820168241 : Int) * (737739805583473383158496665689225576069212519137303191522179162023490666844288566941077448668023503079849195117763923873955784979841229005471981201171875 : Int) = (1117385590696418147947062884014221986141197596043235861886686645653843726792241979341966197861966249093376969556800315260191848021009827 : Int) * 574208316435 * 1284794706847449568598473769489763861833664629893063195411291591289978504304956665880856554870673279679750089960509444696259286737617431640625 := rfl
  have hBridge31 : (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogP6) = N3.frac (1117385590696418147947062884014221986141197596043235861886686645653843726792241979341966197861966249093376969556800315260191848021009827) (737739805583473383158496665689225576069212519137303191522179162023490666844288566941077448668023503079849195117763923873955784979841229005471981201171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (574208316435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (24452502547 : Int) * (24452502547 : Int) * (329715190663117091109225 : Int) = (597924880811041487209 : Int) * 574208316435 * 574208316435 := rfl
  have hBridge36 : (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) = N3.frac (597924880811041487209) (329715190663117091109225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G011082F03LogY ^ 2) = (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogY) := pow_two q11EdgeS001G011082F03LogY
  have hBridge38 : (q11EdgeS001G011082F03LogY ^ 2) = N3.frac (597924880811041487209) (329715190663117091109225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 329715190663117091109225 - (597924880811041487209 : Int) * 1) * (329715190663117091109225 : Int) = (329117265782306049622016 : Int) * 1 * 329715190663117091109225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G011082F03LogY ^ 2)) = N3.frac (329117265782306049622016) (329715190663117091109225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (737739805583473383158496665689225576069212519137303191522179162023490666844288566941077448668023503079849195117763923873955784979841229005471981201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (329715190663117091109225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (736401944915192067496207078511400593249326090831478626511654239865401051123272923872405242293774198456858711522295814069302114959581762918809600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (329117265782306049622016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1117385590696418147947062884014221986141197596043235861886686645653843726792241979341966197861966249093376969556800315260191848021009827 : Int) * 329715190663117091109225 * (736401944915192067496207078511400593249326090831478626511654239865401051123272923872405242293774198456858711522295814069302114959581762918809600000000000 : Int) = (1117385590696418147947062884014221986141197596043235861886686645653843726792241979341966197861966249093376969556800315260191848021009827 : Int) * 737739805583473383158496665689225576069212519137303191522179162023490666844288566941077448668023503079849195117763923873955784979841229005471981201171875 * (329117265782306049622016 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogP6) / ((1 : Rat) - (q11EdgeS001G011082F03LogY ^ 2))) = N3.frac (1117385590696418147947062884014221986141197596043235861886686645653843726792241979341966197861966249093376969556800315260191848021009827) (736401944915192067496207078511400593249326090831478626511654239865401051123272923872405242293774198456858711522295814069302114959581762918809600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (736401944915192067496207078511400593249326090831478626511654239865401051123272923872405242293774198456858711522295814069302114959581762918809600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (368200972457596033748103539255700296624663045415739313255827119932700525561636461936202621146887099228429355761147907034651057479790881459404800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1117385590696418147947062884014221986141197596043235861886686645653843726792241979341966197861966249093376969556800315260191848021009827 : Int) * (368200972457596033748103539255700296624663045415739313255827119932700525561636461936202621146887099228429355761147907034651057479790881459404800000000000 : Int) = (1117385590696418147947062884014221986141197596043235861886686645653843726792241979341966197861966249093376969556800315260191848021009827 : Int) * 1 * 736401944915192067496207078511400593249326090831478626511654239865401051123272923872405242293774198456858711522295814069302114959581762918809600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogP6) / ((1 : Rat) - (q11EdgeS001G011082F03LogY ^ 2)))) = N3.frac (1117385590696418147947062884014221986141197596043235861886686645653843726792241979341966197861966249093376969556800315260191848021009827) (368200972457596033748103539255700296624663045415739313255827119932700525561636461936202621146887099228429355761147907034651057479790881459404800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G011082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G011082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G011082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G011082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1197321637965 : Int) * 274877906944 - (299330409491 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G011082F03LogUp - q11EdgeS001G011082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1197321637964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (299330409491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1197321637964 : Int) = (1 : Int) * 1099511627776 * (299330409491 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G011082F03LogUp - q11EdgeS001G011082F03LogDown) / q11EdgeS001G011082F03LogDown) = N3.frac (1) (1197321637964) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5220847957392371630619314244640872311097699278919850410112971586797442346901407118399436761543667126748105722498388050173193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (368200972457596033748103539255700296624663045415739313255827119932700525561636461936202621146887099228429355761147907034651057479790881459404800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2577406807203172236236724774789902076372641317910175192790789839528903678931455233553418348028209694599005490328035349242557402358536170215833600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((444925818033067125892675505649372827143196426094031712361835856106761928699425893711340148166372283596217611598453347099291902824 : Int) * 368200972457596033748103539255700296624663045415739313255827119932700525561636461936202621146887099228429355761147907034651057479790881459404800000000000 - (1117385590696418147947062884014221986141197596043235861886686645653843726792241979341966197861966249093376969556800315260191848021009827 : Int) * 5220847957392371630619314244640872311097699278919850410112971586797442346901407118399436761543667126748105722498388050173193359375) * (2577406807203172236236724774789902076372641317910175192790789839528903678931455233553418348028209694599005490328035349242557402358536170215833600000000000 : Int) = (219649153060498328851551942410604696486934393149740984670575368036231762623523273980636177007394792794517246145087222228264424407663102236529865757390987 : Int) * 5220847957392371630619314244640872311097699278919850410112971586797442346901407118399436761543667126748105722498388050173193359375 * 368200972457596033748103539255700296624663045415739313255827119932700525561636461936202621146887099228429355761147907034651057479790881459404800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogP6) / ((1 : Rat) - (q11EdgeS001G011082F03LogY ^ 2))))) = N3.frac (219649153060498328851551942410604696486934393149740984670575368036231762623523273980636177007394792794517246145087222228264424407663102236529865757390987) (2577406807203172236236724774789902076372641317910175192790789839528903678931455233553418348028209694599005490328035349242557402358536170215833600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G011082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2577406807203172236236724774789902076372641317910175192790789839528903678931455233553418348028209694599005490328035349242557402358536170215833600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5033997670318695773899853075761527492915315074043310923419511405329889997912998503034020210992597059763682598296944041489369926481515957452800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((219649153060498328851551942410604696486934393149740984670575368036231762623523273980636177007394792794517246145087222228264424407663102236529865757390987 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 2577406807203172236236724774789902076372641317910175192790789839528903678931455233553418348028209694599005490328035349242557402358536170215833600000000000) * (5033997670318695773899853075761527492915315074043310923419511405329889997912998503034020210992597059763682598296944041489369926481515957452800000000000000000000 : Int) = (17875508712704971098876487507494075485250285123168740555407998954973387797954101672304529954918397520542638720129019772809182019295066181723098884213059787349463 : Int) * 2577406807203172236236724774789902076372641317910175192790789839528903678931455233553418348028209694599005490328035349242557402358536170215833600000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogP6) / ((1 : Rat) - (q11EdgeS001G011082F03LogY ^ 2))))) + ((q11EdgeS001G011082F03LogK : Rat) * L2.lo)) = N3.frac (17875508712704971098876487507494075485250285123168740555407998954973387797954101672304529954918397520542638720129019772809182019295066181723098884213059787349463) (5033997670318695773899853075761527492915315074043310923419511405329889997912998503034020210992597059763682598296944041489369926481515957452800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5220847957392371630619314244640872311097699278919850410112971586797442346901407118399436761543667126748105722498388050173193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (368200972457596033748103539255700296624663045415739313255827119932700525561636461936202621146887099228429355761147907034651057479790881459404800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (515481361440634447247344954957980415274528263582035038558157967905780735786291046710683669605641938919801098065607069848511480471707234043166720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((444925818033067125892675505649372827143196426094031712361835856106761928699425893711340148166372283596217611598453347099291902824 : Int) * 368200972457596033748103539255700296624663045415739313255827119932700525561636461936202621146887099228429355761147907034651057479790881459404800000000000 + (1117385590696418147947062884014221986141197596043235861886686645653843726792241979341966197861966249093376969556800315260191848021009827 : Int) * 5220847957392371630619314244640872311097699278919850410112971586797442346901407118399436761543667126748105722498388050173193359375) * (515481361440634447247344954957980415274528263582035038558157967905780735786291046710683669605641938919801098065607069848511480471707234043166720000000000 : Int) = (43929830612099668898990042432091753549162953869769758129468342528306765807427262626889670419756500716408803242522941907108399640573503175843147610305713 : Int) * 5220847957392371630619314244640872311097699278919850410112971586797442346901407118399436761543667126748105722498388050173193359375 * 368200972457596033748103539255700296624663045415739313255827119932700525561636461936202621146887099228429355761147907034651057479790881459404800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogP6) / ((1 : Rat) - (q11EdgeS001G011082F03LogY ^ 2))))) = N3.frac (43929830612099668898990042432091753549162953869769758129468342528306765807427262626889670419756500716408803242522941907108399640573503175843147610305713) (515481361440634447247344954957980415274528263582035038558157967905780735786291046710683669605641938919801098065607069848511480471707234043166720000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (515481361440634447247344954957980415274528263582035038558157967905780735786291046710683669605641938919801098065607069848511480471707234043166720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1197321637964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (515481361440634447247344954957980415274528263582035038558157967905780735786291046710683669605641938919801098065607069848511480471707234043166720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((43929830612099668898990042432091753549162953869769758129468342528306765807427262626889670419756500716408803242522941907108399640573503175843147610305713 : Int) * 1197321637964 + (1 : Int) * 515481361440634447247344954957980415274528263582035038558157967905780735786291046710683669605641938919801098065607069848511480471707234043166720000000000) * (515481361440634447247344954957980415274528263582035038558157967905780735786291046710683669605641938919801098065607069848511480471707234043166720000000000 : Int) = (43929830612530197626690304273884805969771200074718428009733370490866395899536169639812301405546718586917287097600575204543555379867155770039627610305713 : Int) * 515481361440634447247344954957980415274528263582035038558157967905780735786291046710683669605641938919801098065607069848511480471707234043166720000000000 * 1197321637964 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogP6) / ((1 : Rat) - (q11EdgeS001G011082F03LogY ^ 2))))) + ((q11EdgeS001G011082F03LogUp - q11EdgeS001G011082F03LogDown) / q11EdgeS001G011082F03LogDown)) = N3.frac (43929830612530197626690304273884805969771200074718428009733370490866395899536169639812301405546718586917287097600575204543555379867155770039627610305713) (515481361440634447247344954957980415274528263582035038558157967905780735786291046710683669605641938919801098065607069848511480471707234043166720000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G011082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (515481361440634447247344954957980415274528263582035038558157967905780735786291046710683669605641938919801098065607069848511480471707234043166720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5033997670318695773899853075761527492915315074043310923419511405329889997912998503034020210992597059763682598296944041489369926481515957452800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((43929830612530197626690304273884805969771200074718428009733370490866395899536169639812301405546718586917287097600575204543555379867155770039627610305713 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 515481361440634447247344954957980415274528263582035038558157967905780735786291046710683669605641938919801098065607069848511480471707234043166720000000000) * (5033997670318695773899853075761527492915315074043310923419511405329889997912998503034020210992597059763682598296944041489369926481515957452800000000000000000000 : Int) = (17875508712709175511561617610999612974592287527656632480720410460847706338653538241476541377603936732081381456619364894425292136371849098441616578169954824167977 : Int) * 515481361440634447247344954957980415274528263582035038558157967905780735786291046710683669605641938919801098065607069848511480471707234043166720000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogP6) / ((1 : Rat) - (q11EdgeS001G011082F03LogY ^ 2))))) + ((q11EdgeS001G011082F03LogUp - q11EdgeS001G011082F03LogDown) / q11EdgeS001G011082F03LogDown)) + ((q11EdgeS001G011082F03LogK : Rat) * L2.hi)) = N3.frac (17875508712709175511561617610999612974592287527656632480720410460847706338653538241476541377603936732081381456619364894425292136371849098441616578169954824167977) (5033997670318695773899853075761527492915315074043310923419511405329889997912998503034020210992597059763682598296944041489369926481515957452800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5033997670318695773899853075761527492915315074043310923419511405329889997912998503034020210992597059763682598296944041489369926481515957452800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904318390514 : Int) * 5033997670318695773899853075761527492915315074043310923419511405329889997912998503034020210992597059763682598296944041489369926481515957452800000000000000000000 ≤ (17875508712704971098876487507494075485250285123168740555407998954973387797954101672304529954918397520542638720129019772809182019295066181723098884213059787349463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 397231576434214359820409442473586953396136343533371511834150621465397885880331941315912315809186611069669624214195473921967539089675557371515586216475689484288 rfl
  have hInt114 : (17875508712704971098876487507494075485250285123168740555407998954973387797954101672304529954918397520542638720129019772809182019295066181723098884213059787349463 : Int) * 1099511627776 < ((3904318390514 : Int)+1) * 5033997670318695773899853075761527492915315074043310923419511405329889997912998503034020210992597059763682598296944041489369926481515957452800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4636766093884481414079443633287940539519178730509939411585360783864492112032666561718107895183410448694012974082748567567402387391840400081284413783524310515711 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogP6) / ((1 : Rat) - (q11EdgeS001G011082F03LogY ^ 2))))) + ((q11EdgeS001G011082F03LogK : Rat) * L2.lo))) = N3.frac (3904318390514) 1099511627776 := root129_rdn_cert (3904318390514 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5033997670318695773899853075761527492915315074043310923419511405329889997912998503034020210992597059763682598296944041489369926481515957452800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904318390515 : Int)-1) * 5033997670318695773899853075761527492915315074043310923419511405329889997912998503034020210992597059763682598296944041489369926481515957452800000000000000000000 < (17875508712709175511561617610999612974592287527656632480720410460847706338653538241476541377603936732081381456619364894425292136371849098441616578169954824167977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5020032211703677415533298178690901879184154826549563671657515380639805622259431838358704171047814498065667600364114086277487077656109641774975897316256122929151 rfl
  have hInt118 : (17875508712709175511561617610999612974592287527656632480720410460847706338653538241476541377603936732081381456619364894425292136371849098441616578169954824167977 : Int) * 1099511627776 ≤ (3904318390515 : Int) * 5033997670318695773899853075761527492915315074043310923419511405329889997912998503034020210992597059763682598296944041489369926481515957452800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13965458615018358366554897070625613731160247493747251761996024690084375653566664675316039944782561698014997932829955211882848825406315677824102683743877070848 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogP6) / ((1 : Rat) - (q11EdgeS001G011082F03LogY ^ 2))))) + ((q11EdgeS001G011082F03LogUp - q11EdgeS001G011082F03LogDown) / q11EdgeS001G011082F03LogDown)) + ((q11EdgeS001G011082F03LogK : Rat) * L2.hi))) = N3.frac (3904318390515) 1099511627776 := root129_rup_cert (3904318390515 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G011082F03LogPositive.lo = N3.frac (1952159195257) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G011082F03LogPositive.hi = N3.frac (3904318390515) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904318390514 : Int) * 549755813888 = (1952159195257 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogP6) / ((1 : Rat) - (q11EdgeS001G011082F03LogY ^ 2))))) + ((q11EdgeS001G011082F03LogK : Rat) * L2.lo))) = q11EdgeS001G011082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904318390515 : Int) * 1099511627776 = (3904318390515 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082F03LogY * q11EdgeS001G011082F03LogP6) / ((1 : Rat) - (q11EdgeS001G011082F03LogY ^ 2))))) + ((q11EdgeS001G011082F03LogUp - q11EdgeS001G011082F03LogDown) / q11EdgeS001G011082F03LogDown)) + ((q11EdgeS001G011082F03LogK : Rat) * L2.hi))) = q11EdgeS001G011082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G011082F03LogValue : QI := ⟨((1952159195257 : Rat) / 549755813888), ((3904318390515 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G011082F03LogValue_exact : logI q11EdgeS001G011082F03LogArgument = q11EdgeS001G011082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G011082F03LogArgument q11EdgeS001G011082F03LogK q11EdgeS001G011082F03LogPositive q11EdgeS001G011082F03LogValue q11EdgeS001G011082F03LogK_exact q11EdgeS001G011082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F03LogArgument = N3.frac (873889578813254838661026435335547511373676841) (25078154723405459334410359353144696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25078154723405459334410359353144696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25078154723405459334410359353144696024999999 rfl
  have hInt7 : (0 : Int) * 25078154723405459334410359353144696025000000 < (873889578813254838661026435335547511373676841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 873889578813254838661026435335547511373676840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G011082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082F03LogPositive.lo = N3.frac (1952159195257) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G011082F03LogPositive.hi = N3.frac (3904318390515) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G011082F03LogValue.lo = N3.frac (1952159195257) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G011082F03LogValue.hi = N3.frac (3904318390515) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1952159195257 : Int) * 549755813888 = (1952159195257 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G011082F03LogPositive.lo = q11EdgeS001G011082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3904318390515 : Int) * 1099511627776 = (3904318390515 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G011082F03LogPositive.hi = q11EdgeS001G011082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G011082F03AtanMagnitude : Rat := ((29558159840049649822029 : Rat) / 452510423450000000000)
def q11EdgeS001G011082F03AtanReduced : Rat := ((452510423450000000000 : Rat) / 29558159840049649822029)
def q11EdgeS001G011082F03AtanRatio : Rat := ((452510423450000000000 : Rat) / 29558159840049649822029)
def q11EdgeS001G011082F03AtanDown : Rat := ((16832592927 : Rat) / 1099511627776)
def q11EdgeS001G011082F03AtanUp : Rat := ((526018529 : Rat) / 34359738368)
def q11EdgeS001G011082F03AtanIndex : Nat := 0
theorem q11EdgeS001G011082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G011082F03AtanArgument = q11EdgeS001G011082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G011082F03AtanArgument = N3.frac (29558159840049649822029) (452510423450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt5 : (0 : Int) * 452510423450000000000 ≤ (29558159840049649822029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29558159840049649822029 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G011082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G011082F03AtanMagnitude = N3.frac (29558159840049649822029) (452510423450000000000) := rfl
  have hInt8 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29558159840049649822029 : Int) * 452510423450000000000 = (29558159840049649822029 : Int) * 452510423450000000000 := rfl
  have hBridge11 : q11EdgeS001G011082F03AtanArgument = q11EdgeS001G011082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G011082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G011082F03AtanMagnitude = q11EdgeS001G011082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G011082F03AtanMagnitude = N3.frac (29558159840049649822029) (452510423450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt5 : (1 : Int) * 452510423450000000000 < (29558159840049649822029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29105649416599649822028 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G011082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29558159840049649822029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29558159840049649822029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 452510423450000000000 * (29558159840049649822029 : Int) = (452510423450000000000 : Int) * 1 * (29558159840049649822029 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G011082F03AtanMagnitude) = N3.frac (452510423450000000000) (29558159840049649822029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G011082F03AtanReduced = N3.frac (452510423450000000000) (29558159840049649822029) := rfl
  have hInt14 : (29558159840049649822029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29558159840049649822029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (452510423450000000000 : Int) * 29558159840049649822029 = (452510423450000000000 : Int) * 29558159840049649822029 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G011082F03AtanMagnitude) = q11EdgeS001G011082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G011082F03AtanIndex_exact : atIdx q11EdgeS001G011082F03AtanReduced = q11EdgeS001G011082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G011082F03AtanReduced = N3.frac (452510423450000000000) (29558159840049649822029) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29558159840049649822029 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29558159840049649822028 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (452510423450000000000 : Int) * 8 < (1 : Int) * 29558159840049649822029 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25938076452449649822028 rfl
  have hBridge13 : q11EdgeS001G011082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G011082F03AtanIndex]
theorem q11EdgeS001G011082F03AtanRatio_exact : (q11EdgeS001G011082F03AtanReduced - (q11EdgeS001G011082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G011082F03AtanReduced * ((q11EdgeS001G011082F03AtanIndex : Rat) / 4)) = q11EdgeS001G011082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G011082F03AtanReduced = N3.frac (452510423450000000000) (29558159840049649822029) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G011082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G011082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G011082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G011082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29558159840049649822029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29558159840049649822029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((452510423450000000000 : Int) * 1 - (0 : Int) * 29558159840049649822029) * (29558159840049649822029 : Int) = (452510423450000000000 : Int) * 29558159840049649822029 * 1 := rfl
  have hBridge16 : (q11EdgeS001G011082F03AtanReduced - ((q11EdgeS001G011082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (452510423450000000000) (29558159840049649822029) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29558159840049649822029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (452510423450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29558159840049649822029 * 1 := rfl
  have hBridge22 : (q11EdgeS001G011082F03AtanReduced * ((q11EdgeS001G011082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G011082F03AtanReduced * ((q11EdgeS001G011082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29558159840049649822029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29558159840049649822029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (452510423450000000000 : Int) * 1 * (29558159840049649822029 : Int) = (452510423450000000000 : Int) * 29558159840049649822029 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082F03AtanReduced - ((q11EdgeS001G011082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082F03AtanReduced * ((q11EdgeS001G011082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (452510423450000000000) (29558159840049649822029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G011082F03AtanRatio = N3.frac (452510423450000000000) (29558159840049649822029) := rfl
  have hInt35 : (29558159840049649822029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29558159840049649822029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (452510423450000000000 : Int) * 29558159840049649822029 = (452510423450000000000 : Int) * 29558159840049649822029 := rfl
  have hBridge38 : ((q11EdgeS001G011082F03AtanReduced - ((q11EdgeS001G011082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082F03AtanReduced * ((q11EdgeS001G011082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G011082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G011082F03AtanDown_exact : rdn q11EdgeS001G011082F03AtanRatio = q11EdgeS001G011082F03AtanDown := by
  have hBridge1 : q11EdgeS001G011082F03AtanRatio = N3.frac (452510423450000000000) (29558159840049649822029) := rfl
  have hInt2 : 0 < (29558159840049649822029 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (16832592927 : Int) * 29558159840049649822029 ≤ (452510423450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14361354824087845811117 rfl
  have hInt4 : (452510423450000000000 : Int) * 1099511627776 < ((16832592927 : Int)+1) * 29558159840049649822029 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15196805015961804010911 rfl
  have hBridge5 : (rdn q11EdgeS001G011082F03AtanRatio) = N3.frac (16832592927) 1099511627776 := root129_rdn_cert (16832592927 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082F03AtanDown = N3.frac (16832592927) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16832592927 : Int) * 1099511627776 = (16832592927 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G011082F03AtanRatio) = q11EdgeS001G011082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G011082F03AtanUp_exact : rup q11EdgeS001G011082F03AtanRatio = q11EdgeS001G011082F03AtanUp := by
  have hBridge1 : q11EdgeS001G011082F03AtanRatio = N3.frac (452510423450000000000) (29558159840049649822029) := rfl
  have hInt2 : 0 < (29558159840049649822029 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((16832592928 : Int)-1) * 29558159840049649822029 < (452510423450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14361354824087845811116 rfl
  have hInt4 : (452510423450000000000 : Int) * 1099511627776 ≤ (16832592928 : Int) * 29558159840049649822029 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15196805015961804010912 rfl
  have hBridge5 : (rup q11EdgeS001G011082F03AtanRatio) = N3.frac (16832592928) 1099511627776 := root129_rup_cert (16832592928 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082F03AtanUp = N3.frac (526018529) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16832592928 : Int) * 34359738368 = (526018529 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G011082F03AtanRatio) = q11EdgeS001G011082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G011082F03AtanH0 : Rat := ((994088546339878264160416962311617058730760898997448145469530620393789960221296895618720706151861231817526603354569796949917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G011082F03AtanH1 : Rat := ((822239386881089548728511941773093864569856508317886664939273639519747389442903797627791461748221801 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G011082F03AtanH2 : Rat := ((136024452842423523027037302215376940769019664234914168354814520954618224157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G011082F03AtanH3 : Rat := ((16073588017367661111966208749467335287355304907911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G011082F03AtanH4 : Rat := ((13295633990099106107921975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G011082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082F03AtanP1 : Rat := ((283336184646090427329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G011082F03AtanP2 : Rat := ((80279393529803448814089185358169830074241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G011082F03AtanP3 : Rat := ((22746057068436547128407023156725372921141317070365683485332289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G011082F03AtanP4 : Rat := ((6444781025513047840894993672139942525826608434368550807676317542580672703571726081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G011082F03AtanP5 : Rat := ((1826039666648384944264182582757345692696679067857012697777058361297105410582022018590757152275424467649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G011082F03AtanP6 : Rat := ((517383112160572208415425918705066098900086102267457928758603721011373902303082647205178793792615156527191230424204745979521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G011082F03AtanH6_exact : hsum (-q11EdgeS001G011082F03AtanDown ^ 2) 6 0 = q11EdgeS001G011082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G011082F03AtanDown = N3.frac (16832592927) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16832592927 : Int) * (16832592927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (283336184646090427329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F03AtanDown ^ 2) = (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) := pow_two q11EdgeS001G011082F03AtanDown
  have hBridge8 : (q11EdgeS001G011082F03AtanDown ^ 2) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F03AtanDown ^ 2)) = N3.frac (-283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G011082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G011082F03AtanH5_exact : hsum (-q11EdgeS001G011082F03AtanDown ^ 2) 5 1 = q11EdgeS001G011082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G011082F03AtanDown = N3.frac (16832592927) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16832592927 : Int) * (16832592927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (283336184646090427329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F03AtanDown ^ 2) = (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) := pow_two q11EdgeS001G011082F03AtanDown
  have hBridge8 : (q11EdgeS001G011082F03AtanDown ^ 2) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F03AtanDown ^ 2)) = N3.frac (-283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-283336184646090427329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F03AtanDown ^ 2)) * q11EdgeS001G011082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082F03AtanDown ^ 2)) * q11EdgeS001G011082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082F03AtanDown ^ 2)) * q11EdgeS001G011082F03AtanH6)) = q11EdgeS001G011082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F03AtanDown ^ 2) 5 0 q11EdgeS001G011082F03AtanH6 q11EdgeS001G011082F03AtanH5 q11EdgeS001G011082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1296869a7e69b267 : q11EdgeS001G011082F03AtanH4 = N3.frac (13295633990099106107921975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G011082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F03AtanH4_exact : hsum (-q11EdgeS001G011082F03AtanDown ^ 2) 4 2 = q11EdgeS001G011082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G011082F03AtanDown = N3.frac (16832592927) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16832592927 : Int) * (16832592927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (283336184646090427329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F03AtanDown ^ 2) = (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) := pow_two q11EdgeS001G011082F03AtanDown
  have hBridge8 : (q11EdgeS001G011082F03AtanDown ^ 2) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F03AtanDown ^ 2)) = N3.frac (-283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F03AtanH4 = N3.frac (13295633990099106107921975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1296869a7e69b267
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-283336184646090427329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-283336184646090427329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F03AtanDown ^ 2)) * q11EdgeS001G011082F03AtanH5) = N3.frac (-283336184646090427329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-283336184646090427329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295633990099106107921975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082F03AtanDown ^ 2)) * q11EdgeS001G011082F03AtanH5)) = N3.frac (13295633990099106107921975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295633990099106107921975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295633990099106107921975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082F03AtanDown ^ 2)) * q11EdgeS001G011082F03AtanH5)) = q11EdgeS001G011082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F03AtanDown ^ 2) 4 1 q11EdgeS001G011082F03AtanH5 q11EdgeS001G011082F03AtanH4 q11EdgeS001G011082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0547ebb7f69a5138 : q11EdgeS001G011082F03AtanH3 = N3.frac (16073588017367661111966208749467335287355304907911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G011082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F03AtanH3_exact : hsum (-q11EdgeS001G011082F03AtanDown ^ 2) 3 3 = q11EdgeS001G011082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G011082F03AtanDown = N3.frac (16832592927) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16832592927 : Int) * (16832592927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (283336184646090427329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F03AtanDown ^ 2) = (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) := pow_two q11EdgeS001G011082F03AtanDown
  have hBridge8 : (q11EdgeS001G011082F03AtanDown ^ 2) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F03AtanDown ^ 2)) = N3.frac (-283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F03AtanH3 = N3.frac (16073588017367661111966208749467335287355304907911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0547ebb7f69a5138
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F03AtanH4 = N3.frac (13295633990099106107921975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1296869a7e69b267
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-283336184646090427329 : Int) * (13295633990099106107921975 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-418570467467284039189201487396846979993294975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F03AtanDown ^ 2)) * q11EdgeS001G011082F03AtanH4) = N3.frac (-418570467467284039189201487396846979993294975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-418570467467284039189201487396846979993294975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16073588017367661111966208749467335287355304907911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082F03AtanDown ^ 2)) * q11EdgeS001G011082F03AtanH4)) = N3.frac (16073588017367661111966208749467335287355304907911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16073588017367661111966208749467335287355304907911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16073588017367661111966208749467335287355304907911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082F03AtanDown ^ 2)) * q11EdgeS001G011082F03AtanH4)) = q11EdgeS001G011082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F03AtanDown ^ 2) 3 2 q11EdgeS001G011082F03AtanH4 q11EdgeS001G011082F03AtanH3 q11EdgeS001G011082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_44c0f5ca8f2575dd : q11EdgeS001G011082F03AtanH2 = N3.frac (136024452842423523027037302215376940769019664234914168354814520954618224157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G011082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F03AtanH2_exact : hsum (-q11EdgeS001G011082F03AtanDown ^ 2) 2 4 = q11EdgeS001G011082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G011082F03AtanDown = N3.frac (16832592927) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16832592927 : Int) * (16832592927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (283336184646090427329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F03AtanDown ^ 2) = (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) := pow_two q11EdgeS001G011082F03AtanDown
  have hBridge8 : (q11EdgeS001G011082F03AtanDown ^ 2) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F03AtanDown ^ 2)) = N3.frac (-283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F03AtanH2 = N3.frac (136024452842423523027037302215376940769019664234914168354814520954618224157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_44c0f5ca8f2575dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F03AtanH3 = N3.frac (16073588017367661111966208749467335287355304907911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0547ebb7f69a5138
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-283336184646090427329 : Int) * (16073588017367661111966208749467335287355304907911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-4554229102414070175321068365556989939319164901698284109831308982699719 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F03AtanDown ^ 2)) * q11EdgeS001G011082F03AtanH3) = N3.frac (-4554229102414070175321068365556989939319164901698284109831308982699719) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-4554229102414070175321068365556989939319164901698284109831308982699719 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136024452842423523027037302215376940769019664234914168354814520954618224157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082F03AtanDown ^ 2)) * q11EdgeS001G011082F03AtanH3)) = N3.frac (136024452842423523027037302215376940769019664234914168354814520954618224157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136024452842423523027037302215376940769019664234914168354814520954618224157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136024452842423523027037302215376940769019664234914168354814520954618224157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082F03AtanDown ^ 2)) * q11EdgeS001G011082F03AtanH3)) = q11EdgeS001G011082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F03AtanDown ^ 2) 2 3 q11EdgeS001G011082F03AtanH3 q11EdgeS001G011082F03AtanH2 q11EdgeS001G011082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_17aaa678dee87315 : q11EdgeS001G011082F03AtanH1 = N3.frac (822239386881089548728511941773093864569856508317886664939273639519747389442903797627791461748221801) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G011082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F03AtanH1_exact : hsum (-q11EdgeS001G011082F03AtanDown ^ 2) 1 5 = q11EdgeS001G011082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G011082F03AtanDown = N3.frac (16832592927) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16832592927 : Int) * (16832592927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (283336184646090427329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F03AtanDown ^ 2) = (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) := pow_two q11EdgeS001G011082F03AtanDown
  have hBridge8 : (q11EdgeS001G011082F03AtanDown ^ 2) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F03AtanDown ^ 2)) = N3.frac (-283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F03AtanH1 = N3.frac (822239386881089548728511941773093864569856508317886664939273639519747389442903797627791461748221801) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_17aaa678dee87315
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F03AtanH2 = N3.frac (136024452842423523027037302215376940769019664234914168354814520954618224157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_44c0f5ca8f2575dd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-283336184646090427329 : Int) * (136024452842423523027037302215376940769019664234914168354814520954618224157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-38540649486944331190471700727899850728244263141550496779126497269068327547604710349647240786653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F03AtanDown ^ 2)) * q11EdgeS001G011082F03AtanH2) = N3.frac (-38540649486944331190471700727899850728244263141550496779126497269068327547604710349647240786653) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-38540649486944331190471700727899850728244263141550496779126497269068327547604710349647240786653 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822239386881089548728511941773093864569856508317886664939273639519747389442903797627791461748221801 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082F03AtanDown ^ 2)) * q11EdgeS001G011082F03AtanH2)) = N3.frac (822239386881089548728511941773093864569856508317886664939273639519747389442903797627791461748221801) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822239386881089548728511941773093864569856508317886664939273639519747389442903797627791461748221801 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822239386881089548728511941773093864569856508317886664939273639519747389442903797627791461748221801 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082F03AtanDown ^ 2)) * q11EdgeS001G011082F03AtanH2)) = q11EdgeS001G011082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F03AtanDown ^ 2) 1 4 q11EdgeS001G011082F03AtanH2 q11EdgeS001G011082F03AtanH1 q11EdgeS001G011082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ce07d9dd4f785861 : q11EdgeS001G011082F03AtanH0 = N3.frac (994088546339878264160416962311617058730760898997448145469530620393789960221296895618720706151861231817526603354569796949917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G011082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F03AtanH0_exact : hsum (-q11EdgeS001G011082F03AtanDown ^ 2) 0 6 = q11EdgeS001G011082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G011082F03AtanDown = N3.frac (16832592927) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16832592927 : Int) * (16832592927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (283336184646090427329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082F03AtanDown ^ 2) = (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) := pow_two q11EdgeS001G011082F03AtanDown
  have hBridge8 : (q11EdgeS001G011082F03AtanDown ^ 2) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082F03AtanDown ^ 2)) = N3.frac (-283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082F03AtanH0 = N3.frac (994088546339878264160416962311617058730760898997448145469530620393789960221296895618720706151861231817526603354569796949917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce07d9dd4f785861
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082F03AtanH1 = N3.frac (822239386881089548728511941773093864569856508317886664939273639519747389442903797627791461748221801) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_17aaa678dee87315
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-283336184646090427329 : Int) * (822239386881089548728511941773093864569856508317886664939273639519747389442903797627791461748221801 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-77656723581542857111918909542512886175831241802906970273231874359374255186964313692754860991833285296117854937987999843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082F03AtanDown ^ 2)) * q11EdgeS001G011082F03AtanH1) = N3.frac (-77656723581542857111918909542512886175831241802906970273231874359374255186964313692754860991833285296117854937987999843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-77656723581542857111918909542512886175831241802906970273231874359374255186964313692754860991833285296117854937987999843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994088546339878264160416962311617058730760898997448145469530620393789960221296895618720706151861231817526603354569796949917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082F03AtanDown ^ 2)) * q11EdgeS001G011082F03AtanH1)) = N3.frac (994088546339878264160416962311617058730760898997448145469530620393789960221296895618720706151861231817526603354569796949917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994088546339878264160416962311617058730760898997448145469530620393789960221296895618720706151861231817526603354569796949917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994088546339878264160416962311617058730760898997448145469530620393789960221296895618720706151861231817526603354569796949917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082F03AtanDown ^ 2)) * q11EdgeS001G011082F03AtanH1)) = q11EdgeS001G011082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082F03AtanDown ^ 2) 0 5 q11EdgeS001G011082F03AtanH1 q11EdgeS001G011082F03AtanH0 q11EdgeS001G011082F03AtanH1_exact hBridge33
theorem q11EdgeS001G011082F03AtanP0_exact : (q11EdgeS001G011082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G011082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G011082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4d6611279df8a90d : q11EdgeS001G011082F03AtanP1 = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G011082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F03AtanP1_exact : (q11EdgeS001G011082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G011082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G011082F03AtanP1 = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4d6611279df8a90d
  have hBridge2 : q11EdgeS001G011082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082F03AtanDown = N3.frac (16832592927) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16832592927 : Int) * (16832592927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (283336184646090427329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F03AtanDown ^ 2) = (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) := pow_two q11EdgeS001G011082F03AtanDown
  have hBridge10 : (q11EdgeS001G011082F03AtanDown ^ 2) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (283336184646090427329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (283336184646090427329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F03AtanP0 * (q11EdgeS001G011082F03AtanDown ^ 2)) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (283336184646090427329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (283336184646090427329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F03AtanP0 * (q11EdgeS001G011082F03AtanDown ^ 2)) = q11EdgeS001G011082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F03AtanDown ^ 2) 0 q11EdgeS001G011082F03AtanP0 q11EdgeS001G011082F03AtanP1 q11EdgeS001G011082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b2c5e5287c04c776 : q11EdgeS001G011082F03AtanP2 = N3.frac (80279393529803448814089185358169830074241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G011082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F03AtanP2_exact : (q11EdgeS001G011082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G011082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G011082F03AtanP2 = N3.frac (80279393529803448814089185358169830074241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b2c5e5287c04c776
  have hBridge2 : q11EdgeS001G011082F03AtanP1 = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4d6611279df8a90d
  have hBridge3 : q11EdgeS001G011082F03AtanDown = N3.frac (16832592927) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16832592927 : Int) * (16832592927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (283336184646090427329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F03AtanDown ^ 2) = (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) := pow_two q11EdgeS001G011082F03AtanDown
  have hBridge10 : (q11EdgeS001G011082F03AtanDown ^ 2) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (283336184646090427329 : Int) * (283336184646090427329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (80279393529803448814089185358169830074241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F03AtanP1 * (q11EdgeS001G011082F03AtanDown ^ 2)) = N3.frac (80279393529803448814089185358169830074241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80279393529803448814089185358169830074241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (80279393529803448814089185358169830074241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F03AtanP1 * (q11EdgeS001G011082F03AtanDown ^ 2)) = q11EdgeS001G011082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F03AtanDown ^ 2) 1 q11EdgeS001G011082F03AtanP1 q11EdgeS001G011082F03AtanP2 q11EdgeS001G011082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8a7178086e14e864 : q11EdgeS001G011082F03AtanP3 = N3.frac (22746057068436547128407023156725372921141317070365683485332289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G011082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F03AtanP3_exact : (q11EdgeS001G011082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G011082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G011082F03AtanP3 = N3.frac (22746057068436547128407023156725372921141317070365683485332289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a7178086e14e864
  have hBridge2 : q11EdgeS001G011082F03AtanP2 = N3.frac (80279393529803448814089185358169830074241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b2c5e5287c04c776
  have hBridge3 : q11EdgeS001G011082F03AtanDown = N3.frac (16832592927) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16832592927 : Int) * (16832592927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (283336184646090427329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F03AtanDown ^ 2) = (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) := pow_two q11EdgeS001G011082F03AtanDown
  have hBridge10 : (q11EdgeS001G011082F03AtanDown ^ 2) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80279393529803448814089185358169830074241 : Int) * (283336184646090427329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (22746057068436547128407023156725372921141317070365683485332289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F03AtanP2 * (q11EdgeS001G011082F03AtanDown ^ 2)) = N3.frac (22746057068436547128407023156725372921141317070365683485332289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22746057068436547128407023156725372921141317070365683485332289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (22746057068436547128407023156725372921141317070365683485332289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F03AtanP2 * (q11EdgeS001G011082F03AtanDown ^ 2)) = q11EdgeS001G011082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F03AtanDown ^ 2) 2 q11EdgeS001G011082F03AtanP2 q11EdgeS001G011082F03AtanP3 q11EdgeS001G011082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c7ad2384699c159e : q11EdgeS001G011082F03AtanP4 = N3.frac (6444781025513047840894993672139942525826608434368550807676317542580672703571726081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G011082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F03AtanP4_exact : (q11EdgeS001G011082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G011082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G011082F03AtanP4 = N3.frac (6444781025513047840894993672139942525826608434368550807676317542580672703571726081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c7ad2384699c159e
  have hBridge2 : q11EdgeS001G011082F03AtanP3 = N3.frac (22746057068436547128407023156725372921141317070365683485332289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a7178086e14e864
  have hBridge3 : q11EdgeS001G011082F03AtanDown = N3.frac (16832592927) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16832592927 : Int) * (16832592927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (283336184646090427329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F03AtanDown ^ 2) = (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) := pow_two q11EdgeS001G011082F03AtanDown
  have hBridge10 : (q11EdgeS001G011082F03AtanDown ^ 2) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22746057068436547128407023156725372921141317070365683485332289 : Int) * (283336184646090427329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6444781025513047840894993672139942525826608434368550807676317542580672703571726081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F03AtanP3 * (q11EdgeS001G011082F03AtanDown ^ 2)) = N3.frac (6444781025513047840894993672139942525826608434368550807676317542580672703571726081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6444781025513047840894993672139942525826608434368550807676317542580672703571726081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6444781025513047840894993672139942525826608434368550807676317542580672703571726081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F03AtanP3 * (q11EdgeS001G011082F03AtanDown ^ 2)) = q11EdgeS001G011082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F03AtanDown ^ 2) 3 q11EdgeS001G011082F03AtanP3 q11EdgeS001G011082F03AtanP4 q11EdgeS001G011082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1797b2d5ee318ba3 : q11EdgeS001G011082F03AtanP5 = N3.frac (1826039666648384944264182582757345692696679067857012697777058361297105410582022018590757152275424467649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G011082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F03AtanP5_exact : (q11EdgeS001G011082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G011082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G011082F03AtanP5 = N3.frac (1826039666648384944264182582757345692696679067857012697777058361297105410582022018590757152275424467649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1797b2d5ee318ba3
  have hBridge2 : q11EdgeS001G011082F03AtanP4 = N3.frac (6444781025513047840894993672139942525826608434368550807676317542580672703571726081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c7ad2384699c159e
  have hBridge3 : q11EdgeS001G011082F03AtanDown = N3.frac (16832592927) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16832592927 : Int) * (16832592927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (283336184646090427329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F03AtanDown ^ 2) = (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) := pow_two q11EdgeS001G011082F03AtanDown
  have hBridge10 : (q11EdgeS001G011082F03AtanDown ^ 2) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6444781025513047840894993672139942525826608434368550807676317542580672703571726081 : Int) * (283336184646090427329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1826039666648384944264182582757345692696679067857012697777058361297105410582022018590757152275424467649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F03AtanP4 * (q11EdgeS001G011082F03AtanDown ^ 2)) = N3.frac (1826039666648384944264182582757345692696679067857012697777058361297105410582022018590757152275424467649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1826039666648384944264182582757345692696679067857012697777058361297105410582022018590757152275424467649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1826039666648384944264182582757345692696679067857012697777058361297105410582022018590757152275424467649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F03AtanP4 * (q11EdgeS001G011082F03AtanDown ^ 2)) = q11EdgeS001G011082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F03AtanDown ^ 2) 4 q11EdgeS001G011082F03AtanP4 q11EdgeS001G011082F03AtanP5 q11EdgeS001G011082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8ce30f5357788709 : q11EdgeS001G011082F03AtanP6 = N3.frac (517383112160572208415425918705066098900086102267457928758603721011373902303082647205178793792615156527191230424204745979521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G011082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F03AtanP6_exact : (q11EdgeS001G011082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G011082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G011082F03AtanP6 = N3.frac (517383112160572208415425918705066098900086102267457928758603721011373902303082647205178793792615156527191230424204745979521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8ce30f5357788709
  have hBridge2 : q11EdgeS001G011082F03AtanP5 = N3.frac (1826039666648384944264182582757345692696679067857012697777058361297105410582022018590757152275424467649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1797b2d5ee318ba3
  have hBridge3 : q11EdgeS001G011082F03AtanDown = N3.frac (16832592927) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16832592927 : Int) * (16832592927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (283336184646090427329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082F03AtanDown ^ 2) = (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanDown) := pow_two q11EdgeS001G011082F03AtanDown
  have hBridge10 : (q11EdgeS001G011082F03AtanDown ^ 2) = N3.frac (283336184646090427329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1826039666648384944264182582757345692696679067857012697777058361297105410582022018590757152275424467649 : Int) * (283336184646090427329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (517383112160572208415425918705066098900086102267457928758603721011373902303082647205178793792615156527191230424204745979521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082F03AtanP5 * (q11EdgeS001G011082F03AtanDown ^ 2)) = N3.frac (517383112160572208415425918705066098900086102267457928758603721011373902303082647205178793792615156527191230424204745979521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (517383112160572208415425918705066098900086102267457928758603721011373902303082647205178793792615156527191230424204745979521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (517383112160572208415425918705066098900086102267457928758603721011373902303082647205178793792615156527191230424204745979521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082F03AtanP5 * (q11EdgeS001G011082F03AtanDown ^ 2)) = q11EdgeS001G011082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082F03AtanDown ^ 2) 5 q11EdgeS001G011082F03AtanP5 q11EdgeS001G011082F03AtanP6 q11EdgeS001G011082F03AtanP5_exact hBridge19
def q11EdgeS001G011082F03AtanSeries : QI := ⟨((262977805016163147020957475973389025093577449457493542542225599159740866623748280849288980456165105033783484615404989042377432554202788779814427380878574025697 : Rat) / (5005 * 2 ^ 520)), ((262977805031787498515295722943925932766183854444276879523177647835080580229138563352103120173765770708259046524299189085989289001475585368022181780827571291167 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G011082F03AtanShifted : QI := ⟨((262977805016163147020957475973389025093577449457493542542225599159740866623748280849288980456165105033783484615404989042377432554202788779814427380878574025697 : Rat) / (5005 * 2 ^ 520)), ((262977805031787498515295722943925932766183854444276879523177647835080580229138563352103120173765770708259046524299189085989289001475585368022181780827571291167 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G011082F03AtanPositive : QI := ⟨((509681273730248033315437516133691039888247839043969782316268907291020153530124092379015366915786910286692735833605777658820897202567545887467686996534206168029542354860406173 : Rat) / (95462799072265625 * 2 ^ 520)), ((509681273730546044171688928099879874302373614166331714491181090249020009001552744313369638781629039746582321126663613240843855510664597523675214982579956819792978339071232611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G011082F03AtanValue : QI := ⟨((1710277548085 : Rat) / 1099511627776), ((1710277548087 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b0a3f5daa4340fd4 : q11EdgeS001G011082F03AtanSeries.lo = N3.frac (262977805016163147020957475973389025093577449457493542542225599159740866623748280849288980456165105033783484615404989042377432554202788779814427380878574025697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6fa06a4c720b06f : q11EdgeS001G011082F03AtanSeries.hi = N3.frac (262977805031787498515295722943925932766183854444276879523177647835080580229138563352103120173765770708259046524299189085989289001475585368022181780827571291167) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F03AtanSeries_exact : atser q11EdgeS001G011082F03AtanRatio = q11EdgeS001G011082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G011082F03AtanRatio q11EdgeS001G011082F03AtanDown q11EdgeS001G011082F03AtanUp q11EdgeS001G011082F03AtanH0 q11EdgeS001G011082F03AtanP6 q11EdgeS001G011082F03AtanSeries
    q11EdgeS001G011082F03AtanDown_exact q11EdgeS001G011082F03AtanUp_exact q11EdgeS001G011082F03AtanH0_exact q11EdgeS001G011082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F03AtanDown = N3.frac (16832592927) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G011082F03AtanUp = N3.frac (526018529) (34359738368) := rfl
  have hBridge6 : q11EdgeS001G011082F03AtanH0 = N3.frac (994088546339878264160416962311617058730760898997448145469530620393789960221296895618720706151861231817526603354569796949917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce07d9dd4f785861
  have hBridge7 : q11EdgeS001G011082F03AtanP6 = N3.frac (517383112160572208415425918705066098900086102267457928758603721011373902303082647205178793792615156527191230424204745979521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8ce30f5357788709
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (16832592927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16832592927 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G011082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (16832592927 : Int) * (994088546339878264160416962311617058730760898997448145469530620393789960221296895618720706151861231817526603354569796949917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (16733087833932346607347672153177350872723949505792607044479688214850430839144613479958735447160264758577205658260466037266999067437059 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanH0) = N3.frac (16733087833932346607347672153177350872723949505792607044479688214850430839144613479958735447160264758577205658260466037266999067437059) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16832592927 : Int) * (517383112160572208415425918705066098900086102267457928758603721011373902303082647205178793792615156527191230424204745979521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8708899314303295443646268196887372615413071804718210993892142884691933634459257977642328882163965388592596988414896016774716871447967 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanP6) = N3.frac (8708899314303295443646268196887372615413071804718210993892142884691933634459257977642328882163965388592596988414896016774716871447967) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8708899314303295443646268196887372615413071804718210993892142884691933634459257977642328882163965388592596988414896016774716871447967 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (8708899314303295443646268196887372615413071804718210993892142884691933634459257977642328882163965388592596988414896016774716871447967 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanP6) / (13 : Rat)) = N3.frac (8708899314303295443646268196887372615413071804718210993892142884691933634459257977642328882163965388592596988414896016774716871447967) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((16733087833932346607347672153177350872723949505792607044479688214850430839144613479958735447160264758577205658260466037266999067437059 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (8708899314303295443646268196887372615413071804718210993892142884691933634459257977642328882163965388592596988414896016774716871447967 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (262977805016163147020957475973389025093577449457493542542225599159740866623748280849288980456165105033783484615404989042377432554202788779814427380878574025697 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanH0) - ((q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanP6) / (13 : Rat))) = N3.frac (262977805016163147020957475973389025093577449457493542542225599159740866623748280849288980456165105033783484615404989042377432554202788779814427380878574025697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((16733087833932346607347672153177350872723949505792607044479688214850430839144613479958735447160264758577205658260466037266999067437059 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (8708899314303295443646268196887372615413071804718210993892142884691933634459257977642328882163965388592596988414896016774716871447967 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (262977805016163147020964181825861038631069057084005145819139467225030499646213577799310193245063638662426269208644255295726648853883868249747343912869588960287 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanH0) + ((q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanP6) / (13 : Rat))) = N3.frac (262977805016163147020964181825861038631069057084005145819139467225030499646213577799310193245063638662426269208644255295726648853883868249747343912869588960287) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((526018529 : Int) * 1099511627776 - (16832592927 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G011082F03AtanUp - q11EdgeS001G011082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((262977805016163147020964181825861038631069057084005145819139467225030499646213577799310193245063638662426269208644255295726648853883868249747343912869588960287 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (262977805031787498515295722943925932766183854444276879523177647835080580229138563352103120173765770708259046524299189085989289001475585368022181780827571291167 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanH0) + ((q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G011082F03AtanUp - q11EdgeS001G011082F03AtanDown)) = N3.frac (262977805031787498515295722943925932766183854444276879523177647835080580229138563352103120173765770708259046524299189085989289001475585368022181780827571291167) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G011082F03AtanSeries.lo = N3.frac (262977805016163147020957475973389025093577449457493542542225599159740866623748280849288980456165105033783484615404989042377432554202788779814427380878574025697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0a3f5daa4340fd4
  have hBridge52 : q11EdgeS001G011082F03AtanSeries.hi = N3.frac (262977805031787498515295722943925932766183854444276879523177647835080580229138563352103120173765770708259046524299189085989289001475585368022181780827571291167) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6fa06a4c720b06f
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (262977805016163147020957475973389025093577449457493542542225599159740866623748280849288980456165105033783484615404989042377432554202788779814427380878574025697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (262977805016163147020957475973389025093577449457493542542225599159740866623748280849288980456165105033783484615404989042377432554202788779814427380878574025697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanH0) - ((q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanP6) / (13 : Rat))) = q11EdgeS001G011082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (262977805031787498515295722943925932766183854444276879523177647835080580229138563352103120173765770708259046524299189085989289001475585368022181780827571291167 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (262977805031787498515295722943925932766183854444276879523177647835080580229138563352103120173765770708259046524299189085989289001475585368022181780827571291167 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanH0) + ((q11EdgeS001G011082F03AtanDown * q11EdgeS001G011082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G011082F03AtanUp - q11EdgeS001G011082F03AtanDown)) = q11EdgeS001G011082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ffde85c1ea8f804f : q11EdgeS001G011082F03AtanShifted.lo = N3.frac (262977805016163147020957475973389025093577449457493542542225599159740866623748280849288980456165105033783484615404989042377432554202788779814427380878574025697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40498c7abb4e59db : q11EdgeS001G011082F03AtanShifted.hi = N3.frac (262977805031787498515295722943925932766183854444276879523177647835080580229138563352103120173765770708259046524299189085989289001475585368022181780827571291167) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F03AtanShifted_exact : atanS q11EdgeS001G011082F03AtanReduced = q11EdgeS001G011082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G011082F03AtanReduced q11EdgeS001G011082F03AtanRatio q11EdgeS001G011082F03AtanIndex q11EdgeS001G011082F03AtanSeries q11EdgeS001G011082F03AtanShifted
    q11EdgeS001G011082F03AtanIndex_exact q11EdgeS001G011082F03AtanRatio_exact q11EdgeS001G011082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F03AtanSeries.lo = N3.frac (262977805016163147020957475973389025093577449457493542542225599159740866623748280849288980456165105033783484615404989042377432554202788779814427380878574025697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0a3f5daa4340fd4
  have hBridge5 : q11EdgeS001G011082F03AtanSeries.hi = N3.frac (262977805031787498515295722943925932766183854444276879523177647835080580229138563352103120173765770708259046524299189085989289001475585368022181780827571291167) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6fa06a4c720b06f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (262977805016163147020957475973389025093577449457493542542225599159740866623748280849288980456165105033783484615404989042377432554202788779814427380878574025697 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (262977805016163147020957475973389025093577449457493542542225599159740866623748280849288980456165105033783484615404989042377432554202788779814427380878574025697 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G011082F03AtanSeries.lo) = N3.frac (262977805016163147020957475973389025093577449457493542542225599159740866623748280849288980456165105033783484615404989042377432554202788779814427380878574025697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (262977805031787498515295722943925932766183854444276879523177647835080580229138563352103120173765770708259046524299189085989289001475585368022181780827571291167 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (262977805031787498515295722943925932766183854444276879523177647835080580229138563352103120173765770708259046524299189085989289001475585368022181780827571291167 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G011082F03AtanSeries.hi) = N3.frac (262977805031787498515295722943925932766183854444276879523177647835080580229138563352103120173765770708259046524299189085989289001475585368022181780827571291167) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G011082F03AtanShifted.lo = N3.frac (262977805016163147020957475973389025093577449457493542542225599159740866623748280849288980456165105033783484615404989042377432554202788779814427380878574025697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffde85c1ea8f804f
  have hBridge17 : q11EdgeS001G011082F03AtanShifted.hi = N3.frac (262977805031787498515295722943925932766183854444276879523177647835080580229138563352103120173765770708259046524299189085989289001475585368022181780827571291167) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40498c7abb4e59db
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (262977805016163147020957475973389025093577449457493542542225599159740866623748280849288980456165105033783484615404989042377432554202788779814427380878574025697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (262977805016163147020957475973389025093577449457493542542225599159740866623748280849288980456165105033783484615404989042377432554202788779814427380878574025697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G011082F03AtanSeries.lo) = q11EdgeS001G011082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (262977805031787498515295722943925932766183854444276879523177647835080580229138563352103120173765770708259046524299189085989289001475585368022181780827571291167 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (262977805031787498515295722943925932766183854444276879523177647835080580229138563352103120173765770708259046524299189085989289001475585368022181780827571291167 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G011082F03AtanSeries.hi) = q11EdgeS001G011082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G011082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_214c999d12c9728b : q11EdgeS001G011082F03AtanPositive.lo = N3.frac (509681273730248033315437516133691039888247839043969782316268907291020153530124092379015366915786910286692735833605777658820897202567545887467686996534206168029542354860406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2d8a3c24e765dd7 : q11EdgeS001G011082F03AtanPositive.hi = N3.frac (509681273730546044171688928099879874302373614166331714491181090249020009001552744313369638781629039746582321126663613240843855510664597523675214982579956819792978339071232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082F03AtanPositive_exact : atanP q11EdgeS001G011082F03AtanMagnitude = q11EdgeS001G011082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G011082F03AtanMagnitude q11EdgeS001G011082F03AtanReduced q11EdgeS001G011082F03AtanShifted q11EdgeS001G011082F03AtanPositive
    q11EdgeS001G011082F03AtanReduced_exact q11EdgeS001G011082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F03AtanMagnitude = N3.frac (29558159840049649822029) (452510423450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt7 : (1 : Int) * 452510423450000000000 < (29558159840049649822029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29105649416599649822028 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G011082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G011082F03AtanShifted.lo = N3.frac (262977805016163147020957475973389025093577449457493542542225599159740866623748280849288980456165105033783484615404989042377432554202788779814427380878574025697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffde85c1ea8f804f
  have hBridge24 : q11EdgeS001G011082F03AtanShifted.hi = N3.frac (262977805031787498515295722943925932766183854444276879523177647835080580229138563352103120173765770708259046524299189085989289001475585368022181780827571291167) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40498c7abb4e59db
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (262977805031787498515295722943925932766183854444276879523177647835080580229138563352103120173765770708259046524299189085989289001475585368022181780827571291167 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (509681273730248033315437516133691039888247839043969782316268907291020153530124092379015366915786910286692735833605777658820897202567545887467686996534206168029542354860406173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082F03AtanShifted.hi) = N3.frac (509681273730248033315437516133691039888247839043969782316268907291020153530124092379015366915786910286692735833605777658820897202567545887467686996534206168029542354860406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (262977805016163147020957475973389025093577449457493542542225599159740866623748280849288980456165105033783484615404989042377432554202788779814427380878574025697 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (509681273730546044171688928099879874302373614166331714491181090249020009001552744313369638781629039746582321126663613240843855510664597523675214982579956819792978339071232611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082F03AtanShifted.lo) = N3.frac (509681273730546044171688928099879874302373614166331714491181090249020009001552744313369638781629039746582321126663613240843855510664597523675214982579956819792978339071232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G011082F03AtanPositive.lo = N3.frac (509681273730248033315437516133691039888247839043969782316268907291020153530124092379015366915786910286692735833605777658820897202567545887467686996534206168029542354860406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_214c999d12c9728b
  have hBridge46 : q11EdgeS001G011082F03AtanPositive.hi = N3.frac (509681273730546044171688928099879874302373614166331714491181090249020009001552744313369638781629039746582321126663613240843855510664597523675214982579956819792978339071232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2d8a3c24e765dd7
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (509681273730248033315437516133691039888247839043969782316268907291020153530124092379015366915786910286692735833605777658820897202567545887467686996534206168029542354860406173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (509681273730248033315437516133691039888247839043969782316268907291020153530124092379015366915786910286692735833605777658820897202567545887467686996534206168029542354860406173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082F03AtanShifted.hi) = q11EdgeS001G011082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (509681273730546044171688928099879874302373614166331714491181090249020009001552744313369638781629039746582321126663613240843855510664597523675214982579956819792978339071232611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (509681273730546044171688928099879874302373614166331714491181090249020009001552744313369638781629039746582321126663613240843855510664597523675214982579956819792978339071232611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082F03AtanShifted.lo) = q11EdgeS001G011082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G011082F03AtanValue_exact : atanI q11EdgeS001G011082F03AtanArgument = q11EdgeS001G011082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G011082F03AtanArgument q11EdgeS001G011082F03AtanMagnitude q11EdgeS001G011082F03AtanPositive q11EdgeS001G011082F03AtanValue
    q11EdgeS001G011082F03AtanMagnitude_exact q11EdgeS001G011082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F03AtanArgument = N3.frac (29558159840049649822029) (452510423450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt7 : (0 : Int) * 452510423450000000000 ≤ (29558159840049649822029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29558159840049649822029 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G011082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082F03AtanPositive.lo = N3.frac (509681273730248033315437516133691039888247839043969782316268907291020153530124092379015366915786910286692735833605777658820897202567545887467686996534206168029542354860406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_214c999d12c9728b
  have hBridge10 : q11EdgeS001G011082F03AtanPositive.hi = N3.frac (509681273730546044171688928099879874302373614166331714491181090249020009001552744313369638781629039746582321126663613240843855510664597523675214982579956819792978339071232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2d8a3c24e765dd7
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1710277548085 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (509681273730248033315437516133691039888247839043969782316268907291020153530124092379015366915786910286692735833605777658820897202567545887467686996534206168029542354860406173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 102218745355148817613790123462171190760745491441552366666003076830925908495173939009872885340236356875384382647321693907041824020184146225513270662130989048901416527748661248 rfl
  have hInt13 : (509681273730248033315437516133691039888247839043969782316268907291020153530124092379015366915786910286692735833605777658820897202567545887467686996534206168029542354860406173 : Int) * 1099511627776 < ((1710277548085 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 225447654495254983574530165190271484376140377367358418761274389115497084524933983933942450901586649255419374433847069200980823360058981619124914949565548551098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G011082F03AtanPositive.lo) = N3.frac (1710277548085) 1099511627776 := root129_rdn_cert (1710277548085 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1710277548087 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (509681273730546044171688928099879874302373614166331714491181090249020009001552744313369638781629039746582321126663613240843855510664597523675214982579956819792978339071232611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 102218747156654532868119836481286808409753246086843815242673341447759864062262570737378004579734977544191418867588183137791342152804293663113397778662875327319828135344603135 rfl
  have hInt17 : (509681273730546044171688928099879874302373614166331714491181090249020009001552744313369638781629039746582321126663613240843855510664597523675214982579956819792978339071232611 : Int) * 1099511627776 ≤ (1710277548087 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 225447652693749268320200452171155866727132622722066970184604124498663128957845352206437331662088028586612338213580579970231305227438834181524787833033662272680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G011082F03AtanPositive.hi) = N3.frac (1710277548087) 1099511627776 := root129_rup_cert (1710277548087 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G011082F03AtanValue.lo = N3.frac (1710277548085) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G011082F03AtanValue.hi = N3.frac (1710277548087) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1710277548085 : Int) * 1099511627776 = (1710277548085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G011082F03AtanPositive.lo) = q11EdgeS001G011082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1710277548087 : Int) * 1099511627776 = (1710277548087 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G011082F03AtanPositive.hi) = q11EdgeS001G011082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G011082F03 : EV := ⟨⟨((648402564021 : Rat) / 137438953472), ((5187220512173 : Rat) / 1099511627776)⟩, ⟨((1952159195257 : Rat) / 1099511627776), ((3904318390515 : Rat) / 2199023255552)⟩, ⟨((1710277548085 : Rat) / 1099511627776), ((1710277548087 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G011082F03AtU_exact : edge q11EdgeS001G011082F03U q11EdgeS001G011082Y = q11EdgeS001G011082F03 := by
  refine q11Edge082_exact q11EdgeS001G011082F03U q11EdgeS001G011082Y q11EdgeS001G011082F03LogArgument q11EdgeS001G011082F03AtanArgument q11EdgeS001G011082F03LogValue q11EdgeS001G011082F03AtanValue q11EdgeS001G011082F03
    q11EdgeS001G011082F03LogArgument_exact q11EdgeS001G011082F03AtanArgument_exact q11EdgeS001G011082F03LogValue_exact q11EdgeS001G011082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082F03U = N3.frac (29558159840049649822029) (5007809373708773605000) := rfl
  have hBridge5 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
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
  have hInt17 : 0 < (5007809373708773605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5007809373708773604999 rfl
  have hInt18 : (0 : Int) * 5007809373708773605000 ≤ (29558159840049649822029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29558159840049649822029 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G011082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001561874741754721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001561874741754720 rfl
  have hInt22 : (0 : Int) * 1001561874741754721 ≤ (90502084690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90502084690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G011082F03LogValue.lo = N3.frac (1952159195257) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G011082F03LogValue.hi = N3.frac (3904318390515) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1952159195257 : Int) * (1099511627776 : Int) = (1952159195257 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F03LogValue.lo) = N3.frac (1952159195257) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3904318390515 : Int) * (2199023255552 : Int) = (3904318390515 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F03LogValue.hi) = N3.frac (3904318390515) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G011082F03AtanValue.lo = N3.frac (1710277548085) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G011082F03AtanValue.hi = N3.frac (1710277548087) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1952159195257 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (852647567481 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F03LogValue.lo) - (1 : Rat)) = N3.frac (852647567481) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5506144636078444764606213652480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29558159840049649822029 : Int) * (852647567481 : Int) * (5506144636078444764606213652480000 : Int) = (25202693086832917963018891417838949 : Int) * 5007809373708773605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F03LogValue.lo) - (1 : Rat))) = N3.frac (25202693086832917963018891417838949) (5506144636078444764606213652480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8603350993872569944697208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (90502084690000000 : Int) * (1710277548085 : Int) * (8603350993872569944697208832 : Int) = (1209247527345267322801953125 : Int) * 1001561874741754721 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G011082Y * q11EdgeS001G011082F03AtanValue.lo) = N3.frac (1209247527345267322801953125) (8603350993872569944697208832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5506144636078444764606213652480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8603350993872569944697208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5506144636078444764606213652480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((25202693086832917963018891417838949 : Int) * 8603350993872569944697208832 + (1209247527345267322801953125 : Int) * 5506144636078444764606213652480000) * (5506144636078444764606213652480000 : Int) = (25976611504333889049612141417838949 : Int) * 5506144636078444764606213652480000 * 8603350993872569944697208832 := rfl
  have hBridge57 : ((q11EdgeS001G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F03AtanValue.lo)) = N3.frac (25976611504333889049612141417838949) (5506144636078444764606213652480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3904318390515 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705295134963 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F03LogValue.hi) - (1 : Rat)) = N3.frac (1705295134963) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29558159840049649822029 : Int) * (1705295134963 : Int) * (11012289272156889529212427304960000 : Int) = (50405386173695394085877832485499927 : Int) * 5007809373708773605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F03LogValue.hi) - (1 : Rat))) = N3.frac (50405386173695394085877832485499927) (11012289272156889529212427304960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8603350993872569944697208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (90502084690000000 : Int) * (1710277548087 : Int) * (8603350993872569944697208832 : Int) = (1209247527346681417875234375 : Int) * 1001561874741754721 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G011082Y * q11EdgeS001G011082F03AtanValue.hi) = N3.frac (1209247527346681417875234375) (8603350993872569944697208832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8603350993872569944697208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50405386173695394085877832485499927 : Int) * 8603350993872569944697208832 + (1209247527346681417875234375 : Int) * 11012289272156889529212427304960000) * (11012289272156889529212427304960000 : Int) = (51953223008699146300758132485499927 : Int) * 11012289272156889529212427304960000 * 8603350993872569944697208832 := rfl
  have hBridge77 : ((q11EdgeS001G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F03AtanValue.hi)) = N3.frac (51953223008699146300758132485499927) (11012289272156889529212427304960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5506144636078444764606213652480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5187220512168 : Int) * 5506144636078444764606213652480000 ≤ (25976611504333889049612141417838949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5006204654085450528671815826407424 rfl
  have hInt80 : (25976611504333889049612141417838949 : Int) * 1099511627776 < ((5187220512168 : Int)+1) * 5506144636078444764606213652480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499939981992994235934397826072575 rfl
  have hBridge81 : (rdn ((q11EdgeS001G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F03AtanValue.lo))) = N3.frac (5187220512168) 1099511627776 := root129_rdn_cert (5187220512168 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11012289272156889529212427304960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5187220512173 : Int)-1) * 11012289272156889529212427304960000 < (51953223008699146300758132485499927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452954548431991379960616926052351 rfl
  have hInt84 : (51953223008699146300758132485499927 : Int) * 1099511627776 ≤ (5187220512173 : Int) * 11012289272156889529212427304960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10559334723724898149251810378907648 rfl
  have hBridge85 : (rup ((q11EdgeS001G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F03AtanValue.hi))) = N3.frac (5187220512173) 1099511627776 := root129_rup_cert (5187220512173 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G011082F03.g.lo = N3.frac (648402564021) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5187220512168 : Int) * 137438953472 = (648402564021 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F03AtanValue.lo))) = q11EdgeS001G011082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G011082F03.g.hi = N3.frac (5187220512173) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5187220512173 : Int) * 1099511627776 = (5187220512173 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082F03AtanValue.hi))) = q11EdgeS001G011082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G011082F03.l.lo = N3.frac (1952159195257) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1952159195257 : Int) * 1099511627776 = (1952159195257 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F03LogValue.lo) = q11EdgeS001G011082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G011082F03.l.hi = N3.frac (3904318390515) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3904318390515 : Int) * 2199023255552 = (3904318390515 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082F03LogValue.hi) = q11EdgeS001G011082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G011082F03.a.lo = N3.frac (1710277548085) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1710277548085 : Int) * 1099511627776 = (1710277548085 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G011082F03AtanValue.lo = q11EdgeS001G011082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G011082F03.a.hi = N3.frac (1710277548087) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1710277548087 : Int) * 1099511627776 = (1710277548087 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G011082F03AtanValue.hi = q11EdgeS001G011082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G011082F03_exact : edge (q11EdgeS001G011082X + frequencyEdge 3) q11EdgeS001G011082Y = q11EdgeS001G011082F03 := by
  rw [q11EdgeS001G011082F03U_exact]
  exact q11EdgeS001G011082F03AtU_exact

end Li2Lean.P0.Q11Data
end
