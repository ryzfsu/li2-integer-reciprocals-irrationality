/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G034.Coordinates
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
def q11EdgeS003G034082P05U : Rat := ((927531349469181685477 : Rat) / 653866221742897302500)
def q11EdgeS003G034082P05LogArgument : Rat := ((954925250149326084558438740933038552717529 : Rat) / 427541035936331745105434107061776506250000)
def q11EdgeS003G034082P05AtanArgument : Rat := ((927531349469181685477 : Rat) / 307588761012500000000)
theorem q11EdgeS003G034082P05U_exact : q11EdgeS003G034082X - pinnedEdge 5 = q11EdgeS003G034082P05U := by
  have hBridge1 : q11EdgeS003G034082X = N3.frac (2999328586988433650329) (1307732443485794605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (653866221742897302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999328586988433650329 : Int) * 32 - (28 : Int) * 1307732443485794605000) * (653866221742897302500 : Int) = (927531349469181685477 : Int) * 1307732443485794605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G034082X - pinnedEdge 5) = N3.frac (927531349469181685477) (653866221742897302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G034082P05U = N3.frac (927531349469181685477) (653866221742897302500) := rfl
  have hInt9 : (653866221742897302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (653866221742897302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (927531349469181685477 : Int) * 653866221742897302500 = (927531349469181685477 : Int) * 653866221742897302500 := rfl
  have hBridge12 : (q11EdgeS003G034082X - pinnedEdge 5) = q11EdgeS003G034082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G034082P05LogArgument_exact : q11EdgeS003G034082P05U ^ 2 + q11EdgeS003G034082Y ^ 2 = q11EdgeS003G034082P05LogArgument := by
  have hBridge1 : q11EdgeS003G034082P05U = N3.frac (927531349469181685477) (653866221742897302500) := rfl
  have hInt2 : (653866221742897302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (653866221742897302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (427541035936331745105434107061776506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (927531349469181685477 : Int) * (927531349469181685477 : Int) * (427541035936331745105434107061776506250000 : Int) = (860314404248121244533282490933038552717529 : Int) * 653866221742897302500 * 653866221742897302500 := rfl
  have hBridge6 : (q11EdgeS003G034082P05U * q11EdgeS003G034082P05U) = N3.frac (860314404248121244533282490933038552717529) (427541035936331745105434107061776506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P05U ^ 2) = (q11EdgeS003G034082P05U * q11EdgeS003G034082P05U) := pow_two q11EdgeS003G034082P05U
  have hBridge8 : (q11EdgeS003G034082P05U ^ 2) = N3.frac (860314404248121244533282490933038552717529) (427541035936331745105434107061776506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt10 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68406565749813079216869457129884241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123035504405000000 : Int) * (123035504405000000 : Int) * (68406565749813079216869457129884241 : Int) = (15137735344192774404025000000000000 : Int) * 261546488697158921 * 261546488697158921 := rfl
  have hBridge14 : (q11EdgeS003G034082Y * q11EdgeS003G034082Y) = N3.frac (15137735344192774404025000000000000) (68406565749813079216869457129884241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G034082Y ^ 2) = (q11EdgeS003G034082Y * q11EdgeS003G034082Y) := pow_two q11EdgeS003G034082Y
  have hBridge16 : (q11EdgeS003G034082Y ^ 2) = N3.frac (15137735344192774404025000000000000) (68406565749813079216869457129884241) := hBridge15.trans hBridge14
  have hInt17 : (427541035936331745105434107061776506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68406565749813079216869457129884241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (427541035936331745105434107061776506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((860314404248121244533282490933038552717529 : Int) * 68406565749813079216869457129884241 + (15137735344192774404025000000000000 : Int) * 427541035936331745105434107061776506250000) * (427541035936331745105434107061776506250000 : Int) = (954925250149326084558438740933038552717529 : Int) * 427541035936331745105434107061776506250000 * 68406565749813079216869457129884241 := rfl
  have hBridge21 : ((q11EdgeS003G034082P05U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = N3.frac (954925250149326084558438740933038552717529) (427541035936331745105434107061776506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G034082P05LogArgument = N3.frac (954925250149326084558438740933038552717529) (427541035936331745105434107061776506250000) := rfl
  have hInt23 : (427541035936331745105434107061776506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (427541035936331745105434107061776506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (954925250149326084558438740933038552717529 : Int) * 427541035936331745105434107061776506250000 = (954925250149326084558438740933038552717529 : Int) * 427541035936331745105434107061776506250000 := rfl
  have hBridge26 : ((q11EdgeS003G034082P05U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = q11EdgeS003G034082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G034082P05AtanArgument_exact : q11EdgeS003G034082P05U / q11EdgeS003G034082Y = q11EdgeS003G034082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G034082P05U = N3.frac (927531349469181685477) (653866221742897302500) := rfl
  have hBridge2 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt3 : (653866221742897302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (307588761012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (123035504405000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (927531349469181685477 : Int) * 261546488697158921 * (307588761012500000000 : Int) = (927531349469181685477 : Int) * 653866221742897302500 * (123035504405000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G034082P05U / q11EdgeS003G034082Y) = N3.frac (927531349469181685477) (307588761012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G034082P05AtanArgument = N3.frac (927531349469181685477) (307588761012500000000) := rfl
  have hInt10 : (307588761012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (307588761012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927531349469181685477 : Int) * 307588761012500000000 = (927531349469181685477 : Int) * 307588761012500000000 := rfl
  have hBridge13 : (q11EdgeS003G034082P05U / q11EdgeS003G034082Y) = q11EdgeS003G034082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G034082P05LogK : Int := 1
def q11EdgeS003G034082P05LogDown : Rat := ((1227895485981 : Rat) / 1099511627776)
def q11EdgeS003G034082P05LogUp : Rat := ((613947742991 : Rat) / 549755813888)
def q11EdgeS003G034082P05LogY : Rat := ((128383858205 : Rat) / 2327407113757)
theorem q11EdgeS003G034082P05LogK_exact : logRed q11EdgeS003G034082P05LogArgument = q11EdgeS003G034082P05LogK := by
  have hBridge1 : q11EdgeS003G034082P05LogArgument = N3.frac (954925250149326084558438740933038552717529) (427541035936331745105434107061776506250000) := rfl
  have hInt2 : (427541035936331745105434107061776506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (94559878834506900719059628471155939094569 : Int) * 954925250149326084558438740933038552717529 + (-211202220045091400392919401579517204323948 : Int) * 427541035936331745105434107061776506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G034082P05LogArgument.num = (954925250149326084558438740933038552717529 : Int) ∧ q11EdgeS003G034082P05LogArgument.den = (427541035936331745105434107061776506250000 : Nat) := N3.canonical hInt2 (94559878834506900719059628471155939094569) (-211202220045091400392919401579517204323948) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 954925250149326084558438740933038552717529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (954925250149326084558438740933038552717529 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 954925250149326084558438740933038552717529 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 427541035936331745105434107061776506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (427541035936331745105434107061776506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 427541035936331745105434107061776506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (427541035936331745105434107061776506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (855082071872663490210868214123553012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (954925250149326084558438740933038552717529 : Int) * 1 * (855082071872663490210868214123553012500000 : Int) = (954925250149326084558438740933038552717529 : Int) * 427541035936331745105434107061776506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G034082P05LogArgument / pow2z (1 : Int)) = N3.frac (954925250149326084558438740933038552717529) (855082071872663490210868214123553012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (855082071872663490210868214123553012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 855082071872663490210868214123553012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (954925250149326084558438740933038552717529 : Int) * 3 ≤ (4 : Int) * 855082071872663490210868214123553012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555552537042675707168156633695096391847413 rfl
  have hBridge42 : (q11EdgeS003G034082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (855082071872663490210868214123553012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 855082071872663490210868214123553012499999 rfl
  have hInt45 : (2 : Int) * 855082071872663490210868214123553012500000 ≤ (954925250149326084558438740933038552717529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1154611606702651273253579794552009633152587 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G034082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G034082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G034082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 954925250149326084558438740933038552717529 : Int) - (Nat.log2 427541035936331745105434107061776506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G034082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G034082P05LogDown_exact : rdn (q11EdgeS003G034082P05LogArgument / pow2z q11EdgeS003G034082P05LogK) = q11EdgeS003G034082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G034082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G034082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P05LogArgument = N3.frac (954925250149326084558438740933038552717529) (427541035936331745105434107061776506250000) := rfl
  have hInt10 : (427541035936331745105434107061776506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (855082071872663490210868214123553012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (954925250149326084558438740933038552717529 : Int) * 1 * (855082071872663490210868214123553012500000 : Int) = (954925250149326084558438740933038552717529 : Int) * 427541035936331745105434107061776506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P05LogArgument / pow2z q11EdgeS003G034082P05LogK) = N3.frac (954925250149326084558438740933038552717529) (855082071872663490210868214123553012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (855082071872663490210868214123553012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1227895485981 : Int) * 855082071872663490210868214123553012500000 ≤ (954925250149326084558438740933038552717529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 365003240915936291279485854109431355985504 rfl
  have hInt18 : (954925250149326084558438740933038552717529 : Int) * 1099511627776 < ((1227895485981 : Int)+1) * 855082071872663490210868214123553012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 490078830956727198931382360014121656514495 rfl
  have hBridge19 : (rdn (q11EdgeS003G034082P05LogArgument / pow2z q11EdgeS003G034082P05LogK)) = N3.frac (1227895485981) 1099511627776 := root129_rdn_cert (1227895485981 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082P05LogDown = N3.frac (1227895485981) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1227895485981 : Int) * 1099511627776 = (1227895485981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G034082P05LogArgument / pow2z q11EdgeS003G034082P05LogK)) = q11EdgeS003G034082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082P05LogUp_exact : rup (q11EdgeS003G034082P05LogArgument / pow2z q11EdgeS003G034082P05LogK) = q11EdgeS003G034082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G034082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G034082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P05LogArgument = N3.frac (954925250149326084558438740933038552717529) (427541035936331745105434107061776506250000) := rfl
  have hInt10 : (427541035936331745105434107061776506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (855082071872663490210868214123553012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (954925250149326084558438740933038552717529 : Int) * 1 * (855082071872663490210868214123553012500000 : Int) = (954925250149326084558438740933038552717529 : Int) * 427541035936331745105434107061776506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P05LogArgument / pow2z q11EdgeS003G034082P05LogK) = N3.frac (954925250149326084558438740933038552717529) (855082071872663490210868214123553012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (855082071872663490210868214123553012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1227895485982 : Int)-1) * 855082071872663490210868214123553012500000 < (954925250149326084558438740933038552717529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365003240915936291279485854109431355985503 rfl
  have hInt18 : (954925250149326084558438740933038552717529 : Int) * 1099511627776 ≤ (1227895485982 : Int) * 855082071872663490210868214123553012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 490078830956727198931382360014121656514496 rfl
  have hBridge19 : (rup (q11EdgeS003G034082P05LogArgument / pow2z q11EdgeS003G034082P05LogK)) = N3.frac (1227895485982) 1099511627776 := root129_rup_cert (1227895485982 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082P05LogUp = N3.frac (613947742991) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1227895485982 : Int) * 549755813888 = (613947742991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G034082P05LogArgument / pow2z q11EdgeS003G034082P05LogK)) = q11EdgeS003G034082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082P05LogY_exact : logCoordinate q11EdgeS003G034082P05LogDown = q11EdgeS003G034082P05LogY := by
  have hBridge1 : q11EdgeS003G034082P05LogDown = N3.frac (1227895485981) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1227895485981 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (128383858205 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G034082P05LogDown - (1 : Rat)) = N3.frac (128383858205) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1227895485981 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2327407113757 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G034082P05LogDown + (1 : Rat)) = N3.frac (2327407113757) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (128383858205 : Int) * 1099511627776 * (2327407113757 : Int) = (128383858205 : Int) * 1099511627776 * (2327407113757 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G034082P05LogDown - (1 : Rat)) / (q11EdgeS003G034082P05LogDown + (1 : Rat))) = N3.frac (128383858205) (2327407113757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G034082P05LogDown = ((q11EdgeS003G034082P05LogDown - (1 : Rat)) / (q11EdgeS003G034082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G034082P05LogDown = N3.frac (128383858205) (2327407113757) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G034082P05LogY = N3.frac (128383858205) (2327407113757) := rfl
  have hInt23 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128383858205 : Int) * 2327407113757 = (128383858205 : Int) * 2327407113757 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G034082P05LogDown = q11EdgeS003G034082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G034082P05LogH0 : Rat := ((3235175789174548139261436358025014520557631860843341640966980838648770981884341285155513940847906348041893573758064865500474332 : Rat) / 3231891770831202990807632392766657656689847489777966367500369596336235603513715085640723757093757875409171829034432692404922557)
def q11EdgeS003G034082P05LogH1 : Rat := ((199243759719727812687206505318909714162191852405718635376630849272101922269100052656818362773027677991 : Rat) / 596639626191469793322982181345794608715632344433386917366601072257379998065737743776108142790392347093)
def q11EdgeS003G034082P05LogH2 : Rat := ((110385620529609792658580286405864715128673227743486176698704459593394438465632 : Rat) / 550728286687557312586447296050370191400287198437220954344014966322065541378785)
def q11EdgeS003G034082P05LogH3 : Rat := ((2911747961755745394983770731898573397616223004762399 : Rat) / 20333992744925640077428411669145375492466016942333893)
def q11EdgeS003G034082P05LogH4 : Rat := ((59733404340261994437603764 : Rat) / 536265563443502224726849851)
def q11EdgeS003G034082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082P05LogP1 : Rat := ((16482415047601545822025 : Rat) / 5416823873166689138655049)
def q11EdgeS003G034082P05LogP2 : Rat := ((271670005801401868026171545396345732975100625 : Rat) / 29341980872908571540300738339315116150744613192401)
def q11EdgeS003G034082P05LogP3 : Rat := ((4477777791603025400207818875243146414492152016212712429322716265625 : Rat) / 158940342478371518783967473607610444848567734036716004139686858967407082649)
def q11EdgeS003G034082P05LogP4 : Rat := ((73804592052133724629603681813203219256989994687088912255256599821001016929386228875390625 : Rat) / 860951841546132457897521185203166823543481016498393820153825501092900430109289673558597608644144801)
def q11EdgeS003G034082P05LogP5 : Rat := ((1216477918622182355286354789802080919776541921385246700064149368112576096005847839877472905930296019808603515625 : Rat) / 4663624488933914849650263193025480024083474011223616691919725247238435214305505174084738466224758838974273923570609945750249)
def q11EdgeS003G034082P05LogP6 : Rat := ((20050493950973267170282555921524521600333763296609029282355992563131773586612966946401109119086491664535042062581951694348945556640625 : Rat) / 25262032467142029826005738727818901253207077100349998025464176478038512649098267292126951923626009715293090834727221932518305692246717243449116857201)
theorem q11EdgeS003G034082P05LogH6_exact : hsum (q11EdgeS003G034082P05LogY ^ 2) 6 0 = q11EdgeS003G034082P05LogH6 := by
  have hBridge1 : q11EdgeS003G034082P05LogY = N3.frac (128383858205) (2327407113757) := rfl
  have hInt2 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128383858205 : Int) * (128383858205 : Int) * (5416823873166689138655049 : Int) = (16482415047601545822025 : Int) * 2327407113757 * 2327407113757 := rfl
  have hBridge6 : (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) = N3.frac (16482415047601545822025) (5416823873166689138655049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P05LogY ^ 2) = (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) := pow_two q11EdgeS003G034082P05LogY
  have hBridge8 : (q11EdgeS003G034082P05LogY ^ 2) = N3.frac (16482415047601545822025) (5416823873166689138655049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G034082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G034082P05LogH5_exact : hsum (q11EdgeS003G034082P05LogY ^ 2) 5 1 = q11EdgeS003G034082P05LogH5 := by
  have hBridge1 : q11EdgeS003G034082P05LogY = N3.frac (128383858205) (2327407113757) := rfl
  have hInt2 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128383858205 : Int) * (128383858205 : Int) * (5416823873166689138655049 : Int) = (16482415047601545822025 : Int) * 2327407113757 * 2327407113757 := rfl
  have hBridge6 : (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) = N3.frac (16482415047601545822025) (5416823873166689138655049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P05LogY ^ 2) = (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) := pow_two q11EdgeS003G034082P05LogY
  have hBridge8 : (q11EdgeS003G034082P05LogY ^ 2) = N3.frac (16482415047601545822025) (5416823873166689138655049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16482415047601545822025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5416823873166689138655049 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G034082P05LogY ^ 2) * q11EdgeS003G034082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082P05LogY ^ 2) * q11EdgeS003G034082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082P05LogY ^ 2) * q11EdgeS003G034082P05LogH6)) = q11EdgeS003G034082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P05LogY ^ 2) 5 0 q11EdgeS003G034082P05LogH6 q11EdgeS003G034082P05LogH5 q11EdgeS003G034082P05LogH6_exact hBridge32
theorem q11EdgeS003G034082P05LogH4_exact : hsum (q11EdgeS003G034082P05LogY ^ 2) 4 2 = q11EdgeS003G034082P05LogH4 := by
  have hBridge1 : q11EdgeS003G034082P05LogY = N3.frac (128383858205) (2327407113757) := rfl
  have hInt2 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128383858205 : Int) * (128383858205 : Int) * (5416823873166689138655049 : Int) = (16482415047601545822025 : Int) * 2327407113757 * 2327407113757 := rfl
  have hBridge6 : (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) = N3.frac (16482415047601545822025) (5416823873166689138655049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P05LogY ^ 2) = (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) := pow_two q11EdgeS003G034082P05LogY
  have hBridge8 : (q11EdgeS003G034082P05LogY ^ 2) = N3.frac (16482415047601545822025) (5416823873166689138655049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P05LogH4 = N3.frac (59733404340261994437603764) (536265563443502224726849851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59585062604833580525205539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16482415047601545822025 : Int) * (1 : Int) * (59585062604833580525205539 : Int) = (16482415047601545822025 : Int) * 5416823873166689138655049 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G034082P05LogY ^ 2) * q11EdgeS003G034082P05LogH5) = N3.frac (16482415047601545822025) (59585062604833580525205539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59585062604833580525205539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (536265563443502224726849851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59585062604833580525205539 + (16482415047601545822025 : Int) * 9) * (536265563443502224726849851 : Int) = (59733404340261994437603764 : Int) * 9 * 59585062604833580525205539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082P05LogY ^ 2) * q11EdgeS003G034082P05LogH5)) = N3.frac (59733404340261994437603764) (536265563443502224726849851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (536265563443502224726849851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (536265563443502224726849851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59733404340261994437603764 : Int) * 536265563443502224726849851 = (59733404340261994437603764 : Int) * 536265563443502224726849851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082P05LogY ^ 2) * q11EdgeS003G034082P05LogH5)) = q11EdgeS003G034082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P05LogY ^ 2) 4 1 q11EdgeS003G034082P05LogH5 q11EdgeS003G034082P05LogH4 q11EdgeS003G034082P05LogH5_exact hBridge32
theorem q11EdgeS003G034082P05LogH3_exact : hsum (q11EdgeS003G034082P05LogY ^ 2) 3 3 = q11EdgeS003G034082P05LogH3 := by
  have hBridge1 : q11EdgeS003G034082P05LogY = N3.frac (128383858205) (2327407113757) := rfl
  have hInt2 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128383858205 : Int) * (128383858205 : Int) * (5416823873166689138655049 : Int) = (16482415047601545822025 : Int) * 2327407113757 * 2327407113757 := rfl
  have hBridge6 : (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) = N3.frac (16482415047601545822025) (5416823873166689138655049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P05LogY ^ 2) = (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) := pow_two q11EdgeS003G034082P05LogY
  have hBridge8 : (q11EdgeS003G034082P05LogY ^ 2) = N3.frac (16482415047601545822025) (5416823873166689138655049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P05LogH3 = N3.frac (2911747961755745394983770731898573397616223004762399) (20333992744925640077428411669145375492466016942333893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P05LogH4 = N3.frac (59733404340261994437603764) (536265563443502224726849851) := rfl
  have hInt19 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (536265563443502224726849851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2904856106417948582489773095592196498923716706047699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16482415047601545822025 : Int) * (59733404340261994437603764 : Int) * (2904856106417948582489773095592196498923716706047699 : Int) = (984550762542401784856805186625271241786614102100 : Int) * 5416823873166689138655049 * 536265563443502224726849851 := rfl
  have hBridge23 : ((q11EdgeS003G034082P05LogY ^ 2) * q11EdgeS003G034082P05LogH4) = N3.frac (984550762542401784856805186625271241786614102100) (2904856106417948582489773095592196498923716706047699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2904856106417948582489773095592196498923716706047699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20333992744925640077428411669145375492466016942333893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2904856106417948582489773095592196498923716706047699 + (984550762542401784856805186625271241786614102100 : Int) * 7) * (20333992744925640077428411669145375492466016942333893 : Int) = (2911747961755745394983770731898573397616223004762399 : Int) * 7 * 2904856106417948582489773095592196498923716706047699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082P05LogY ^ 2) * q11EdgeS003G034082P05LogH4)) = N3.frac (2911747961755745394983770731898573397616223004762399) (20333992744925640077428411669145375492466016942333893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20333992744925640077428411669145375492466016942333893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20333992744925640077428411669145375492466016942333893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2911747961755745394983770731898573397616223004762399 : Int) * 20333992744925640077428411669145375492466016942333893 = (2911747961755745394983770731898573397616223004762399 : Int) * 20333992744925640077428411669145375492466016942333893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082P05LogY ^ 2) * q11EdgeS003G034082P05LogH4)) = q11EdgeS003G034082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P05LogY ^ 2) 3 2 q11EdgeS003G034082P05LogH4 q11EdgeS003G034082P05LogH3 q11EdgeS003G034082P05LogH4_exact hBridge32
theorem q11EdgeS003G034082P05LogH2_exact : hsum (q11EdgeS003G034082P05LogY ^ 2) 2 4 = q11EdgeS003G034082P05LogH2 := by
  have hBridge1 : q11EdgeS003G034082P05LogY = N3.frac (128383858205) (2327407113757) := rfl
  have hInt2 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128383858205 : Int) * (128383858205 : Int) * (5416823873166689138655049 : Int) = (16482415047601545822025 : Int) * 2327407113757 * 2327407113757 := rfl
  have hBridge6 : (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) = N3.frac (16482415047601545822025) (5416823873166689138655049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P05LogY ^ 2) = (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) := pow_two q11EdgeS003G034082P05LogY
  have hBridge8 : (q11EdgeS003G034082P05LogY ^ 2) = N3.frac (16482415047601545822025) (5416823873166689138655049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P05LogH2 = N3.frac (110385620529609792658580286405864715128673227743486176698704459593394438465632) (550728286687557312586447296050370191400287198437220954344014966322065541378785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P05LogH3 = N3.frac (2911747961755745394983770731898573397616223004762399) (20333992744925640077428411669145375492466016942333893) := rfl
  have hInt19 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20333992744925640077428411669145375492466016942333893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (110145657337511462517289459210074038280057439687444190868802993264413108275757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16482415047601545822025 : Int) * (2911747961755745394983770731898573397616223004762399 : Int) * (110145657337511462517289459210074038280057439687444190868802993264413108275757 : Int) = (47992638419666028258165439158135369723157611208397165980293265796266037975 : Int) * 5416823873166689138655049 * 20333992744925640077428411669145375492466016942333893 := rfl
  have hBridge23 : ((q11EdgeS003G034082P05LogY ^ 2) * q11EdgeS003G034082P05LogH3) = N3.frac (47992638419666028258165439158135369723157611208397165980293265796266037975) (110145657337511462517289459210074038280057439687444190868802993264413108275757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (110145657337511462517289459210074038280057439687444190868802993264413108275757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (550728286687557312586447296050370191400287198437220954344014966322065541378785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 110145657337511462517289459210074038280057439687444190868802993264413108275757 + (47992638419666028258165439158135369723157611208397165980293265796266037975 : Int) * 5) * (550728286687557312586447296050370191400287198437220954344014966322065541378785 : Int) = (110385620529609792658580286405864715128673227743486176698704459593394438465632 : Int) * 5 * 110145657337511462517289459210074038280057439687444190868802993264413108275757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082P05LogY ^ 2) * q11EdgeS003G034082P05LogH3)) = N3.frac (110385620529609792658580286405864715128673227743486176698704459593394438465632) (550728286687557312586447296050370191400287198437220954344014966322065541378785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (550728286687557312586447296050370191400287198437220954344014966322065541378785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (550728286687557312586447296050370191400287198437220954344014966322065541378785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (110385620529609792658580286405864715128673227743486176698704459593394438465632 : Int) * 550728286687557312586447296050370191400287198437220954344014966322065541378785 = (110385620529609792658580286405864715128673227743486176698704459593394438465632 : Int) * 550728286687557312586447296050370191400287198437220954344014966322065541378785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082P05LogY ^ 2) * q11EdgeS003G034082P05LogH3)) = q11EdgeS003G034082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P05LogY ^ 2) 2 3 q11EdgeS003G034082P05LogH3 q11EdgeS003G034082P05LogH2 q11EdgeS003G034082P05LogH3_exact hBridge32
theorem q11EdgeS003G034082P05LogH1_exact : hsum (q11EdgeS003G034082P05LogY ^ 2) 1 5 = q11EdgeS003G034082P05LogH1 := by
  have hBridge1 : q11EdgeS003G034082P05LogY = N3.frac (128383858205) (2327407113757) := rfl
  have hInt2 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128383858205 : Int) * (128383858205 : Int) * (5416823873166689138655049 : Int) = (16482415047601545822025 : Int) * 2327407113757 * 2327407113757 := rfl
  have hBridge6 : (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) = N3.frac (16482415047601545822025) (5416823873166689138655049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P05LogY ^ 2) = (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) := pow_two q11EdgeS003G034082P05LogY
  have hBridge8 : (q11EdgeS003G034082P05LogY ^ 2) = N3.frac (16482415047601545822025) (5416823873166689138655049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P05LogH1 = N3.frac (199243759719727812687206505318909714162191852405718635376630849272101922269100052656818362773027677991) (596639626191469793322982181345794608715632344433386917366601072257379998065737743776108142790392347093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P05LogH2 = N3.frac (110385620529609792658580286405864715128673227743486176698704459593394438465632) (550728286687557312586447296050370191400287198437220954344014966322065541378785) := rfl
  have hInt19 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (550728286687557312586447296050370191400287198437220954344014966322065541378785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (596639626191469793322982181345794608715632344433386917366601072257379998065737743776108142790392347093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16482415047601545822025 : Int) * (110385620529609792658580286405864715128673227743486176698704459593394438465632 : Int) * (596639626191469793322982181345794608715632344433386917366601072257379998065737743776108142790392347093 : Int) = (363884322571214912879111536978177923647737594589662921097158519641922913854138064782315176230228960 : Int) * 5416823873166689138655049 * 550728286687557312586447296050370191400287198437220954344014966322065541378785 := rfl
  have hBridge23 : ((q11EdgeS003G034082P05LogY ^ 2) * q11EdgeS003G034082P05LogH2) = N3.frac (363884322571214912879111536978177923647737594589662921097158519641922913854138064782315176230228960) (596639626191469793322982181345794608715632344433386917366601072257379998065737743776108142790392347093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (596639626191469793322982181345794608715632344433386917366601072257379998065737743776108142790392347093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (596639626191469793322982181345794608715632344433386917366601072257379998065737743776108142790392347093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 596639626191469793322982181345794608715632344433386917366601072257379998065737743776108142790392347093 + (363884322571214912879111536978177923647737594589662921097158519641922913854138064782315176230228960 : Int) * 3) * (596639626191469793322982181345794608715632344433386917366601072257379998065737743776108142790392347093 : Int) = (199243759719727812687206505318909714162191852405718635376630849272101922269100052656818362773027677991 : Int) * 3 * 596639626191469793322982181345794608715632344433386917366601072257379998065737743776108142790392347093 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082P05LogY ^ 2) * q11EdgeS003G034082P05LogH2)) = N3.frac (199243759719727812687206505318909714162191852405718635376630849272101922269100052656818362773027677991) (596639626191469793322982181345794608715632344433386917366601072257379998065737743776108142790392347093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (596639626191469793322982181345794608715632344433386917366601072257379998065737743776108142790392347093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (596639626191469793322982181345794608715632344433386917366601072257379998065737743776108142790392347093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (199243759719727812687206505318909714162191852405718635376630849272101922269100052656818362773027677991 : Int) * 596639626191469793322982181345794608715632344433386917366601072257379998065737743776108142790392347093 = (199243759719727812687206505318909714162191852405718635376630849272101922269100052656818362773027677991 : Int) * 596639626191469793322982181345794608715632344433386917366601072257379998065737743776108142790392347093 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082P05LogY ^ 2) * q11EdgeS003G034082P05LogH2)) = q11EdgeS003G034082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P05LogY ^ 2) 1 4 q11EdgeS003G034082P05LogH2 q11EdgeS003G034082P05LogH1 q11EdgeS003G034082P05LogH2_exact hBridge32
theorem q11EdgeS003G034082P05LogH0_exact : hsum (q11EdgeS003G034082P05LogY ^ 2) 0 6 = q11EdgeS003G034082P05LogH0 := by
  have hBridge1 : q11EdgeS003G034082P05LogY = N3.frac (128383858205) (2327407113757) := rfl
  have hInt2 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128383858205 : Int) * (128383858205 : Int) * (5416823873166689138655049 : Int) = (16482415047601545822025 : Int) * 2327407113757 * 2327407113757 := rfl
  have hBridge6 : (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) = N3.frac (16482415047601545822025) (5416823873166689138655049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P05LogY ^ 2) = (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) := pow_two q11EdgeS003G034082P05LogY
  have hBridge8 : (q11EdgeS003G034082P05LogY ^ 2) = N3.frac (16482415047601545822025) (5416823873166689138655049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P05LogH0 = N3.frac (3235175789174548139261436358025014520557631860843341640966980838648770981884341285155513940847906348041893573758064865500474332) (3231891770831202990807632392766657656689847489777966367500369596336235603513715085640723757093757875409171829034432692404922557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P05LogH1 = N3.frac (199243759719727812687206505318909714162191852405718635376630849272101922269100052656818362773027677991) (596639626191469793322982181345794608715632344433386917366601072257379998065737743776108142790392347093) := rfl
  have hInt19 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (596639626191469793322982181345794608715632344433386917366601072257379998065737743776108142790392347093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3231891770831202990807632392766657656689847489777966367500369596336235603513715085640723757093757875409171829034432692404922557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16482415047601545822025 : Int) * (199243759719727812687206505318909714162191852405718635376630849272101922269100052656818362773027677991 : Int) * (3231891770831202990807632392766657656689847489777966367500369596336235603513715085640723757093757875409171829034432692404922557 : Int) = (3284018343345148453803965258356863867784371065375273466611242312535378370626199514790183754148472632721744723632173095551775 : Int) * 5416823873166689138655049 * 596639626191469793322982181345794608715632344433386917366601072257379998065737743776108142790392347093 := rfl
  have hBridge23 : ((q11EdgeS003G034082P05LogY ^ 2) * q11EdgeS003G034082P05LogH1) = N3.frac (3284018343345148453803965258356863867784371065375273466611242312535378370626199514790183754148472632721744723632173095551775) (3231891770831202990807632392766657656689847489777966367500369596336235603513715085640723757093757875409171829034432692404922557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3231891770831202990807632392766657656689847489777966367500369596336235603513715085640723757093757875409171829034432692404922557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3231891770831202990807632392766657656689847489777966367500369596336235603513715085640723757093757875409171829034432692404922557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3231891770831202990807632392766657656689847489777966367500369596336235603513715085640723757093757875409171829034432692404922557 + (3284018343345148453803965258356863867784371065375273466611242312535378370626199514790183754148472632721744723632173095551775 : Int) * 1) * (3231891770831202990807632392766657656689847489777966367500369596336235603513715085640723757093757875409171829034432692404922557 : Int) = (3235175789174548139261436358025014520557631860843341640966980838648770981884341285155513940847906348041893573758064865500474332 : Int) * 1 * 3231891770831202990807632392766657656689847489777966367500369596336235603513715085640723757093757875409171829034432692404922557 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082P05LogY ^ 2) * q11EdgeS003G034082P05LogH1)) = N3.frac (3235175789174548139261436358025014520557631860843341640966980838648770981884341285155513940847906348041893573758064865500474332) (3231891770831202990807632392766657656689847489777966367500369596336235603513715085640723757093757875409171829034432692404922557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3231891770831202990807632392766657656689847489777966367500369596336235603513715085640723757093757875409171829034432692404922557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3231891770831202990807632392766657656689847489777966367500369596336235603513715085640723757093757875409171829034432692404922557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3235175789174548139261436358025014520557631860843341640966980838648770981884341285155513940847906348041893573758064865500474332 : Int) * 3231891770831202990807632392766657656689847489777966367500369596336235603513715085640723757093757875409171829034432692404922557 = (3235175789174548139261436358025014520557631860843341640966980838648770981884341285155513940847906348041893573758064865500474332 : Int) * 3231891770831202990807632392766657656689847489777966367500369596336235603513715085640723757093757875409171829034432692404922557 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082P05LogY ^ 2) * q11EdgeS003G034082P05LogH1)) = q11EdgeS003G034082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P05LogY ^ 2) 0 5 q11EdgeS003G034082P05LogH1 q11EdgeS003G034082P05LogH0 q11EdgeS003G034082P05LogH1_exact hBridge32
theorem q11EdgeS003G034082P05LogP0_exact : (q11EdgeS003G034082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G034082P05LogP0 := by
  have hBridge1 : q11EdgeS003G034082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G034082P05LogP1_exact : (q11EdgeS003G034082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G034082P05LogP1 := by
  have hBridge1 : q11EdgeS003G034082P05LogP1 = N3.frac (16482415047601545822025) (5416823873166689138655049) := rfl
  have hBridge2 : q11EdgeS003G034082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082P05LogY = N3.frac (128383858205) (2327407113757) := rfl
  have hInt4 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (128383858205 : Int) * (128383858205 : Int) * (5416823873166689138655049 : Int) = (16482415047601545822025 : Int) * 2327407113757 * 2327407113757 := rfl
  have hBridge8 : (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) = N3.frac (16482415047601545822025) (5416823873166689138655049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P05LogY ^ 2) = (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) := pow_two q11EdgeS003G034082P05LogY
  have hBridge10 : (q11EdgeS003G034082P05LogY ^ 2) = N3.frac (16482415047601545822025) (5416823873166689138655049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (16482415047601545822025 : Int) * (5416823873166689138655049 : Int) = (16482415047601545822025 : Int) * 1 * 5416823873166689138655049 := rfl
  have hBridge15 : (q11EdgeS003G034082P05LogP0 * (q11EdgeS003G034082P05LogY ^ 2)) = N3.frac (16482415047601545822025) (5416823873166689138655049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16482415047601545822025 : Int) * 5416823873166689138655049 = (16482415047601545822025 : Int) * 5416823873166689138655049 := rfl
  have hBridge19 : (q11EdgeS003G034082P05LogP0 * (q11EdgeS003G034082P05LogY ^ 2)) = q11EdgeS003G034082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P05LogY ^ 2) 0 q11EdgeS003G034082P05LogP0 q11EdgeS003G034082P05LogP1 q11EdgeS003G034082P05LogP0_exact hBridge19
theorem q11EdgeS003G034082P05LogP2_exact : (q11EdgeS003G034082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G034082P05LogP2 := by
  have hBridge1 : q11EdgeS003G034082P05LogP2 = N3.frac (271670005801401868026171545396345732975100625) (29341980872908571540300738339315116150744613192401) := rfl
  have hBridge2 : q11EdgeS003G034082P05LogP1 = N3.frac (16482415047601545822025) (5416823873166689138655049) := rfl
  have hBridge3 : q11EdgeS003G034082P05LogY = N3.frac (128383858205) (2327407113757) := rfl
  have hInt4 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (128383858205 : Int) * (128383858205 : Int) * (5416823873166689138655049 : Int) = (16482415047601545822025 : Int) * 2327407113757 * 2327407113757 := rfl
  have hBridge8 : (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) = N3.frac (16482415047601545822025) (5416823873166689138655049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P05LogY ^ 2) = (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) := pow_two q11EdgeS003G034082P05LogY
  have hBridge10 : (q11EdgeS003G034082P05LogY ^ 2) = N3.frac (16482415047601545822025) (5416823873166689138655049) := hBridge9.trans hBridge8
  have hInt11 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29341980872908571540300738339315116150744613192401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16482415047601545822025 : Int) * (16482415047601545822025 : Int) * (29341980872908571540300738339315116150744613192401 : Int) = (271670005801401868026171545396345732975100625 : Int) * 5416823873166689138655049 * 5416823873166689138655049 := rfl
  have hBridge15 : (q11EdgeS003G034082P05LogP1 * (q11EdgeS003G034082P05LogY ^ 2)) = N3.frac (271670005801401868026171545396345732975100625) (29341980872908571540300738339315116150744613192401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29341980872908571540300738339315116150744613192401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29341980872908571540300738339315116150744613192401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (271670005801401868026171545396345732975100625 : Int) * 29341980872908571540300738339315116150744613192401 = (271670005801401868026171545396345732975100625 : Int) * 29341980872908571540300738339315116150744613192401 := rfl
  have hBridge19 : (q11EdgeS003G034082P05LogP1 * (q11EdgeS003G034082P05LogY ^ 2)) = q11EdgeS003G034082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P05LogY ^ 2) 1 q11EdgeS003G034082P05LogP1 q11EdgeS003G034082P05LogP2 q11EdgeS003G034082P05LogP1_exact hBridge19
theorem q11EdgeS003G034082P05LogP3_exact : (q11EdgeS003G034082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G034082P05LogP3 := by
  have hBridge1 : q11EdgeS003G034082P05LogP3 = N3.frac (4477777791603025400207818875243146414492152016212712429322716265625) (158940342478371518783967473607610444848567734036716004139686858967407082649) := rfl
  have hBridge2 : q11EdgeS003G034082P05LogP2 = N3.frac (271670005801401868026171545396345732975100625) (29341980872908571540300738339315116150744613192401) := rfl
  have hBridge3 : q11EdgeS003G034082P05LogY = N3.frac (128383858205) (2327407113757) := rfl
  have hInt4 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (128383858205 : Int) * (128383858205 : Int) * (5416823873166689138655049 : Int) = (16482415047601545822025 : Int) * 2327407113757 * 2327407113757 := rfl
  have hBridge8 : (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) = N3.frac (16482415047601545822025) (5416823873166689138655049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P05LogY ^ 2) = (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) := pow_two q11EdgeS003G034082P05LogY
  have hBridge10 : (q11EdgeS003G034082P05LogY ^ 2) = N3.frac (16482415047601545822025) (5416823873166689138655049) := hBridge9.trans hBridge8
  have hInt11 : (29341980872908571540300738339315116150744613192401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (158940342478371518783967473607610444848567734036716004139686858967407082649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (271670005801401868026171545396345732975100625 : Int) * (16482415047601545822025 : Int) * (158940342478371518783967473607610444848567734036716004139686858967407082649 : Int) = (4477777791603025400207818875243146414492152016212712429322716265625 : Int) * 29341980872908571540300738339315116150744613192401 * 5416823873166689138655049 := rfl
  have hBridge15 : (q11EdgeS003G034082P05LogP2 * (q11EdgeS003G034082P05LogY ^ 2)) = N3.frac (4477777791603025400207818875243146414492152016212712429322716265625) (158940342478371518783967473607610444848567734036716004139686858967407082649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (158940342478371518783967473607610444848567734036716004139686858967407082649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (158940342478371518783967473607610444848567734036716004139686858967407082649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4477777791603025400207818875243146414492152016212712429322716265625 : Int) * 158940342478371518783967473607610444848567734036716004139686858967407082649 = (4477777791603025400207818875243146414492152016212712429322716265625 : Int) * 158940342478371518783967473607610444848567734036716004139686858967407082649 := rfl
  have hBridge19 : (q11EdgeS003G034082P05LogP2 * (q11EdgeS003G034082P05LogY ^ 2)) = q11EdgeS003G034082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P05LogY ^ 2) 2 q11EdgeS003G034082P05LogP2 q11EdgeS003G034082P05LogP3 q11EdgeS003G034082P05LogP2_exact hBridge19
theorem q11EdgeS003G034082P05LogP4_exact : (q11EdgeS003G034082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G034082P05LogP4 := by
  have hBridge1 : q11EdgeS003G034082P05LogP4 = N3.frac (73804592052133724629603681813203219256989994687088912255256599821001016929386228875390625) (860951841546132457897521185203166823543481016498393820153825501092900430109289673558597608644144801) := rfl
  have hBridge2 : q11EdgeS003G034082P05LogP3 = N3.frac (4477777791603025400207818875243146414492152016212712429322716265625) (158940342478371518783967473607610444848567734036716004139686858967407082649) := rfl
  have hBridge3 : q11EdgeS003G034082P05LogY = N3.frac (128383858205) (2327407113757) := rfl
  have hInt4 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (128383858205 : Int) * (128383858205 : Int) * (5416823873166689138655049 : Int) = (16482415047601545822025 : Int) * 2327407113757 * 2327407113757 := rfl
  have hBridge8 : (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) = N3.frac (16482415047601545822025) (5416823873166689138655049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P05LogY ^ 2) = (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) := pow_two q11EdgeS003G034082P05LogY
  have hBridge10 : (q11EdgeS003G034082P05LogY ^ 2) = N3.frac (16482415047601545822025) (5416823873166689138655049) := hBridge9.trans hBridge8
  have hInt11 : (158940342478371518783967473607610444848567734036716004139686858967407082649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (860951841546132457897521185203166823543481016498393820153825501092900430109289673558597608644144801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4477777791603025400207818875243146414492152016212712429322716265625 : Int) * (16482415047601545822025 : Int) * (860951841546132457897521185203166823543481016498393820153825501092900430109289673558597608644144801 : Int) = (73804592052133724629603681813203219256989994687088912255256599821001016929386228875390625 : Int) * 158940342478371518783967473607610444848567734036716004139686858967407082649 * 5416823873166689138655049 := rfl
  have hBridge15 : (q11EdgeS003G034082P05LogP3 * (q11EdgeS003G034082P05LogY ^ 2)) = N3.frac (73804592052133724629603681813203219256989994687088912255256599821001016929386228875390625) (860951841546132457897521185203166823543481016498393820153825501092900430109289673558597608644144801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (860951841546132457897521185203166823543481016498393820153825501092900430109289673558597608644144801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (860951841546132457897521185203166823543481016498393820153825501092900430109289673558597608644144801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73804592052133724629603681813203219256989994687088912255256599821001016929386228875390625 : Int) * 860951841546132457897521185203166823543481016498393820153825501092900430109289673558597608644144801 = (73804592052133724629603681813203219256989994687088912255256599821001016929386228875390625 : Int) * 860951841546132457897521185203166823543481016498393820153825501092900430109289673558597608644144801 := rfl
  have hBridge19 : (q11EdgeS003G034082P05LogP3 * (q11EdgeS003G034082P05LogY ^ 2)) = q11EdgeS003G034082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P05LogY ^ 2) 3 q11EdgeS003G034082P05LogP3 q11EdgeS003G034082P05LogP4 q11EdgeS003G034082P05LogP3_exact hBridge19
theorem q11EdgeS003G034082P05LogP5_exact : (q11EdgeS003G034082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G034082P05LogP5 := by
  have hBridge1 : q11EdgeS003G034082P05LogP5 = N3.frac (1216477918622182355286354789802080919776541921385246700064149368112576096005847839877472905930296019808603515625) (4663624488933914849650263193025480024083474011223616691919725247238435214305505174084738466224758838974273923570609945750249) := rfl
  have hBridge2 : q11EdgeS003G034082P05LogP4 = N3.frac (73804592052133724629603681813203219256989994687088912255256599821001016929386228875390625) (860951841546132457897521185203166823543481016498393820153825501092900430109289673558597608644144801) := rfl
  have hBridge3 : q11EdgeS003G034082P05LogY = N3.frac (128383858205) (2327407113757) := rfl
  have hInt4 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (128383858205 : Int) * (128383858205 : Int) * (5416823873166689138655049 : Int) = (16482415047601545822025 : Int) * 2327407113757 * 2327407113757 := rfl
  have hBridge8 : (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) = N3.frac (16482415047601545822025) (5416823873166689138655049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P05LogY ^ 2) = (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) := pow_two q11EdgeS003G034082P05LogY
  have hBridge10 : (q11EdgeS003G034082P05LogY ^ 2) = N3.frac (16482415047601545822025) (5416823873166689138655049) := hBridge9.trans hBridge8
  have hInt11 : (860951841546132457897521185203166823543481016498393820153825501092900430109289673558597608644144801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4663624488933914849650263193025480024083474011223616691919725247238435214305505174084738466224758838974273923570609945750249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73804592052133724629603681813203219256989994687088912255256599821001016929386228875390625 : Int) * (16482415047601545822025 : Int) * (4663624488933914849650263193025480024083474011223616691919725247238435214305505174084738466224758838974273923570609945750249 : Int) = (1216477918622182355286354789802080919776541921385246700064149368112576096005847839877472905930296019808603515625 : Int) * 860951841546132457897521185203166823543481016498393820153825501092900430109289673558597608644144801 * 5416823873166689138655049 := rfl
  have hBridge15 : (q11EdgeS003G034082P05LogP4 * (q11EdgeS003G034082P05LogY ^ 2)) = N3.frac (1216477918622182355286354789802080919776541921385246700064149368112576096005847839877472905930296019808603515625) (4663624488933914849650263193025480024083474011223616691919725247238435214305505174084738466224758838974273923570609945750249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4663624488933914849650263193025480024083474011223616691919725247238435214305505174084738466224758838974273923570609945750249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4663624488933914849650263193025480024083474011223616691919725247238435214305505174084738466224758838974273923570609945750249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1216477918622182355286354789802080919776541921385246700064149368112576096005847839877472905930296019808603515625 : Int) * 4663624488933914849650263193025480024083474011223616691919725247238435214305505174084738466224758838974273923570609945750249 = (1216477918622182355286354789802080919776541921385246700064149368112576096005847839877472905930296019808603515625 : Int) * 4663624488933914849650263193025480024083474011223616691919725247238435214305505174084738466224758838974273923570609945750249 := rfl
  have hBridge19 : (q11EdgeS003G034082P05LogP4 * (q11EdgeS003G034082P05LogY ^ 2)) = q11EdgeS003G034082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P05LogY ^ 2) 4 q11EdgeS003G034082P05LogP4 q11EdgeS003G034082P05LogP5 q11EdgeS003G034082P05LogP4_exact hBridge19
theorem q11EdgeS003G034082P05LogP6_exact : (q11EdgeS003G034082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G034082P05LogP6 := by
  have hBridge1 : q11EdgeS003G034082P05LogP6 = N3.frac (20050493950973267170282555921524521600333763296609029282355992563131773586612966946401109119086491664535042062581951694348945556640625) (25262032467142029826005738727818901253207077100349998025464176478038512649098267292126951923626009715293090834727221932518305692246717243449116857201) := rfl
  have hBridge2 : q11EdgeS003G034082P05LogP5 = N3.frac (1216477918622182355286354789802080919776541921385246700064149368112576096005847839877472905930296019808603515625) (4663624488933914849650263193025480024083474011223616691919725247238435214305505174084738466224758838974273923570609945750249) := rfl
  have hBridge3 : q11EdgeS003G034082P05LogY = N3.frac (128383858205) (2327407113757) := rfl
  have hInt4 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (128383858205 : Int) * (128383858205 : Int) * (5416823873166689138655049 : Int) = (16482415047601545822025 : Int) * 2327407113757 * 2327407113757 := rfl
  have hBridge8 : (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) = N3.frac (16482415047601545822025) (5416823873166689138655049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P05LogY ^ 2) = (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) := pow_two q11EdgeS003G034082P05LogY
  have hBridge10 : (q11EdgeS003G034082P05LogY ^ 2) = N3.frac (16482415047601545822025) (5416823873166689138655049) := hBridge9.trans hBridge8
  have hInt11 : (4663624488933914849650263193025480024083474011223616691919725247238435214305505174084738466224758838974273923570609945750249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25262032467142029826005738727818901253207077100349998025464176478038512649098267292126951923626009715293090834727221932518305692246717243449116857201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1216477918622182355286354789802080919776541921385246700064149368112576096005847839877472905930296019808603515625 : Int) * (16482415047601545822025 : Int) * (25262032467142029826005738727818901253207077100349998025464176478038512649098267292126951923626009715293090834727221932518305692246717243449116857201 : Int) = (20050493950973267170282555921524521600333763296609029282355992563131773586612966946401109119086491664535042062581951694348945556640625 : Int) * 4663624488933914849650263193025480024083474011223616691919725247238435214305505174084738466224758838974273923570609945750249 * 5416823873166689138655049 := rfl
  have hBridge15 : (q11EdgeS003G034082P05LogP5 * (q11EdgeS003G034082P05LogY ^ 2)) = N3.frac (20050493950973267170282555921524521600333763296609029282355992563131773586612966946401109119086491664535042062581951694348945556640625) (25262032467142029826005738727818901253207077100349998025464176478038512649098267292126951923626009715293090834727221932518305692246717243449116857201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25262032467142029826005738727818901253207077100349998025464176478038512649098267292126951923626009715293090834727221932518305692246717243449116857201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25262032467142029826005738727818901253207077100349998025464176478038512649098267292126951923626009715293090834727221932518305692246717243449116857201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20050493950973267170282555921524521600333763296609029282355992563131773586612966946401109119086491664535042062581951694348945556640625 : Int) * 25262032467142029826005738727818901253207077100349998025464176478038512649098267292126951923626009715293090834727221932518305692246717243449116857201 = (20050493950973267170282555921524521600333763296609029282355992563131773586612966946401109119086491664535042062581951694348945556640625 : Int) * 25262032467142029826005738727818901253207077100349998025464176478038512649098267292126951923626009715293090834727221932518305692246717243449116857201 := rfl
  have hBridge19 : (q11EdgeS003G034082P05LogP5 * (q11EdgeS003G034082P05LogY ^ 2)) = q11EdgeS003G034082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P05LogY ^ 2) 5 q11EdgeS003G034082P05LogP5 q11EdgeS003G034082P05LogP6 q11EdgeS003G034082P05LogP5_exact hBridge19
def q11EdgeS003G034082P05LogPositive : QI := ⟨((110443577831 : Rat) / 137438953472), ((441774311325 : Rat) / 549755813888)⟩
theorem q11EdgeS003G034082P05LogPositive_exact : logPos q11EdgeS003G034082P05LogArgument q11EdgeS003G034082P05LogK = q11EdgeS003G034082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G034082P05LogArgument q11EdgeS003G034082P05LogK q11EdgeS003G034082P05LogDown q11EdgeS003G034082P05LogUp q11EdgeS003G034082P05LogY q11EdgeS003G034082P05LogH0 q11EdgeS003G034082P05LogP6 q11EdgeS003G034082P05LogPositive
    q11EdgeS003G034082P05LogDown_exact q11EdgeS003G034082P05LogUp_exact q11EdgeS003G034082P05LogY_exact q11EdgeS003G034082P05LogH0_exact q11EdgeS003G034082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P05LogDown = N3.frac (1227895485981) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G034082P05LogUp = N3.frac (613947742991) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G034082P05LogY = N3.frac (128383858205) (2327407113757) := rfl
  have hBridge7 : q11EdgeS003G034082P05LogH0 = N3.frac (3235175789174548139261436358025014520557631860843341640966980838648770981884341285155513940847906348041893573758064865500474332) (3231891770831202990807632392766657656689847489777966367500369596336235603513715085640723757093757875409171829034432692404922557) := rfl
  have hBridge8 : q11EdgeS003G034082P05LogP6 = N3.frac (20050493950973267170282555921524521600333763296609029282355992563131773586612966946401109119086491664535042062581951694348945556640625) (25262032467142029826005738727818901253207077100349998025464176478038512649098267292126951923626009715293090834727221932518305692246717243449116857201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1227895485981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1227895485980 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G034082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2327407113757 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2327407113756 rfl
  have hInt15 : (0 : Int) * 2327407113757 ≤ (128383858205 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128383858205 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G034082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3231891770831202990807632392766657656689847489777966367500369596336235603513715085640723757093757875409171829034432692404922557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7521927898325249833671777909655706500740222928708648264157052768839673267688198635235506954558124171247049012018701644802023383526474316649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128383858205 : Int) * (3235175789174548139261436358025014520557631860843341640966980838648770981884341285155513940847906348041893573758064865500474332 : Int) * (7521927898325249833671777909655706500740222928708648264157052768839673267688198635235506954558124171247049012018701644802023383526474316649 : Int) = (415344349785634162305886838813315078050337066353101864952276887076035797535757895263232973155718366058129843973056108667605292999730094060 : Int) * 2327407113757 * 3231891770831202990807632392766657656689847489777966367500369596336235603513715085640723757093757875409171829034432692404922557 := rfl
  have hBridge21 : (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogH0) = N3.frac (415344349785634162305886838813315078050337066353101864952276887076035797535757895263232973155718366058129843973056108667605292999730094060) (7521927898325249833671777909655706500740222928708648264157052768839673267688198635235506954558124171247049012018701644802023383526474316649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (7521927898325249833671777909655706500740222928708648264157052768839673267688198635235506954558124171247049012018701644802023383526474316649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7521927898325249833671777909655706500740222928708648264157052768839673267688198635235506954558124171247049012018701644802023383526474316649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (415344349785634162305886838813315078050337066353101864952276887076035797535757895263232973155718366058129843973056108667605292999730094060 : Int) * (7521927898325249833671777909655706500740222928708648264157052768839673267688198635235506954558124171247049012018701644802023383526474316649 : Int) = (830688699571268324611773677626630156100674132706203729904553774152071595071515790526465946311436732116259687946112217335210585999460188120 : Int) * 1 * 7521927898325249833671777909655706500740222928708648264157052768839673267688198635235506954558124171247049012018701644802023383526474316649 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogH0)) = N3.frac (830688699571268324611773677626630156100674132706203729904553774152071595071515790526465946311436732116259687946112217335210585999460188120) (7521927898325249833671777909655706500740222928708648264157052768839673267688198635235506954558124171247049012018701644802023383526474316649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (25262032467142029826005738727818901253207077100349998025464176478038512649098267292126951923626009715293090834727221932518305692246717243449116857201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (58795034071986657575930425272231625969517673553971757558966227966950504221326934407038905146196310369365133842976113502361217673759756072333992180308794131614157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128383858205 : Int) * (20050493950973267170282555921524521600333763296609029282355992563131773586612966946401109119086491664535042062581951694348945556640625 : Int) * (58795034071986657575930425272231625969517673553971757558966227966950504221326934407038905146196310369365133842976113502361217673759756072333992180308794131614157 : Int) = (2574159772341962154135137249213987288567709547745886972708684657557144130873883434661111828199532604990581267416232022519454526135014796142578125 : Int) * 2327407113757 * 25262032467142029826005738727818901253207077100349998025464176478038512649098267292126951923626009715293090834727221932518305692246717243449116857201 := rfl
  have hBridge31 : (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogP6) = N3.frac (2574159772341962154135137249213987288567709547745886972708684657557144130873883434661111828199532604990581267416232022519454526135014796142578125) (58795034071986657575930425272231625969517673553971757558966227966950504221326934407038905146196310369365133842976113502361217673759756072333992180308794131614157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2327407113757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (128383858205 : Int) * (128383858205 : Int) * (5416823873166689138655049 : Int) = (16482415047601545822025 : Int) * 2327407113757 * 2327407113757 := rfl
  have hBridge36 : (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) = N3.frac (16482415047601545822025) (5416823873166689138655049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G034082P05LogY ^ 2) = (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogY) := pow_two q11EdgeS003G034082P05LogY
  have hBridge38 : (q11EdgeS003G034082P05LogY ^ 2) = N3.frac (16482415047601545822025) (5416823873166689138655049) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5416823873166689138655049 - (16482415047601545822025 : Int) * 1) * (5416823873166689138655049 : Int) = (5400341458119087592833024 : Int) * 1 * 5416823873166689138655049 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G034082P05LogY ^ 2)) = N3.frac (5400341458119087592833024) (5416823873166689138655049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (58795034071986657575930425272231625969517673553971757558966227966950504221326934407038905146196310369365133842976113502361217673759756072333992180308794131614157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5416823873166689138655049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (58616131420358475803550401026186371990320092824981856049441257643544898179408549720673862578323429853872054425205149058201075143401490177782446401010581039480832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5400341458119087592833024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2574159772341962154135137249213987288567709547745886972708684657557144130873883434661111828199532604990581267416232022519454526135014796142578125 : Int) * 5416823873166689138655049 * (58616131420358475803550401026186371990320092824981856049441257643544898179408549720673862578323429853872054425205149058201075143401490177782446401010581039480832 : Int) = (2574159772341962154135137249213987288567709547745886972708684657557144130873883434661111828199532604990581267416232022519454526135014796142578125 : Int) * 58795034071986657575930425272231625969517673553971757558966227966950504221326934407038905146196310369365133842976113502361217673759756072333992180308794131614157 * (5400341458119087592833024 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogP6) / ((1 : Rat) - (q11EdgeS003G034082P05LogY ^ 2))) = N3.frac (2574159772341962154135137249213987288567709547745886972708684657557144130873883434661111828199532604990581267416232022519454526135014796142578125) (58616131420358475803550401026186371990320092824981856049441257643544898179408549720673862578323429853872054425205149058201075143401490177782446401010581039480832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58616131420358475803550401026186371990320092824981856049441257643544898179408549720673862578323429853872054425205149058201075143401490177782446401010581039480832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (29308065710179237901775200513093185995160046412490928024720628821772449089704274860336931289161714926936027212602574529100537571700745088891223200505290519740416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2574159772341962154135137249213987288567709547745886972708684657557144130873883434661111828199532604990581267416232022519454526135014796142578125 : Int) * (29308065710179237901775200513093185995160046412490928024720628821772449089704274860336931289161714926936027212602574529100537571700745088891223200505290519740416 : Int) = (2574159772341962154135137249213987288567709547745886972708684657557144130873883434661111828199532604990581267416232022519454526135014796142578125 : Int) * 1 * 58616131420358475803550401026186371990320092824981856049441257643544898179408549720673862578323429853872054425205149058201075143401490177782446401010581039480832 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogP6) / ((1 : Rat) - (q11EdgeS003G034082P05LogY ^ 2)))) = N3.frac (2574159772341962154135137249213987288567709547745886972708684657557144130873883434661111828199532604990581267416232022519454526135014796142578125) (29308065710179237901775200513093185995160046412490928024720628821772449089704274860336931289161714926936027212602574529100537571700745088891223200505290519740416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G034082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G034082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G034082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G034082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((613947742991 : Int) * 1099511627776 - (1227895485981 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G034082P05LogUp - q11EdgeS003G034082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1227895485981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1227895485981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1227895485981 : Int) = (1 : Int) * 1099511627776 * (1227895485981 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G034082P05LogUp - q11EdgeS003G034082P05LogDown) / q11EdgeS003G034082P05LogDown) = N3.frac (1) (1227895485981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (7521927898325249833671777909655706500740222928708648264157052768839673267688198635235506954558124171247049012018701644802023383526474316649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (29308065710179237901775200513093185995160046412490928024720628821772449089704274860336931289161714926936027212602574529100537571700745088891223200505290519740416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6770163179051403955310071318524525964881970721285404373710465257829435739721687492737831127796356148122222286111194716222224179062872115533872559316722110060036096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((830688699571268324611773677626630156100674132706203729904553774152071595071515790526465946311436732116259687946112217335210585999460188120 : Int) * 29308065710179237901775200513093185995160046412490928024720628821772449089704274860336931289161714926936027212602574529100537571700745088891223200505290519740416 - (2574159772341962154135137249213987288567709547745886972708684657557144130873883434661111828199532604990581267416232022519454526135014796142578125 : Int) * 7521927898325249833671777909655706500740222928708648264157052768839673267688198635235506954558124171247049012018701644802023383526474316649) * (6770163179051403955310071318524525964881970721285404373710465257829435739721687492737831127796356148122222286111194716222224179062872115533872559316722110060036096 : Int) = (747667103847624718147209346779369822080365424401830522124773528020610201985042145917978912764173522565705405850925810478099401975271512798995491020697446195865605 : Int) * 7521927898325249833671777909655706500740222928708648264157052768839673267688198635235506954558124171247049012018701644802023383526474316649 * 29308065710179237901775200513093185995160046412490928024720628821772449089704274860336931289161714926936027212602574529100537571700745088891223200505290519740416 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogP6) / ((1 : Rat) - (q11EdgeS003G034082P05LogY ^ 2))))) = N3.frac (747667103847624718147209346779369822080365424401830522124773528020610201985042145917978912764173522565705405850925810478099401975271512798995491020697446195865605) (6770163179051403955310071318524525964881970721285404373710465257829435739721687492737831127796356148122222286111194716222224179062872115533872559316722110060036096) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G034082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6770163179051403955310071318524525964881970721285404373710465257829435739721687492737831127796356148122222286111194716222224179062872115533872559316722110060036096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3228265370870305993704829844724905950966821060793592631201965931811063642369121309632220806024721216260062354140851362334358300715862329260765342386590056448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((747667103847624718147209346779369822080365424401830522124773528020610201985042145917978912764173522565705405850925810478099401975271512798995491020697446195865605 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 6770163179051403955310071318524525964881970721285404373710465257829435739721687492737831127796356148122222286111194716222224179062872115533872559316722110060036096) * (3228265370870305993704829844724905950966821060793592631201965931811063642369121309632220806024721216260062354140851362334358300715862329260765342386590056448000000000000000000000 : Int) = (2594178496998720913366675408896390094806020411497335486572618044841922795834863611907699403237772556413512607349148576731023965865662188367477507505312798499334766225996646986441 : Int) * 6770163179051403955310071318524525964881970721285404373710465257829435739721687492737831127796356148122222286111194716222224179062872115533872559316722110060036096 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogP6) / ((1 : Rat) - (q11EdgeS003G034082P05LogY ^ 2))))) + ((q11EdgeS003G034082P05LogK : Rat) * L2.lo)) = N3.frac (2594178496998720913366675408896390094806020411497335486572618044841922795834863611907699403237772556413512607349148576731023965865662188367477507505312798499334766225996646986441) (3228265370870305993704829844724905950966821060793592631201965931811063642369121309632220806024721216260062354140851362334358300715862329260765342386590056448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (7521927898325249833671777909655706500740222928708648264157052768839673267688198635235506954558124171247049012018701644802023383526474316649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (29308065710179237901775200513093185995160046412490928024720628821772449089704274860336931289161714926936027212602574529100537571700745088891223200505290519740416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6770163179051403955310071318524525964881970721285404373710465257829435739721687492737831127796356148122222286111194716222224179062872115533872559316722110060036096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((830688699571268324611773677626630156100674132706203729904553774152071595071515790526465946311436732116259687946112217335210585999460188120 : Int) * 29308065710179237901775200513093185995160046412490928024720628821772449089704274860336931289161714926936027212602574529100537571700745088891223200505290519740416 + (2574159772341962154135137249213987288567709547745886972708684657557144130873883434661111828199532604990581267416232022519454526135014796142578125 : Int) * 7521927898325249833671777909655706500740222928708648264157052768839673267688198635235506954558124171247049012018701644802023383526474316649) * (6770163179051403955310071318524525964881970721285404373710465257829435739721687492737831127796356148122222286111194716222224179062872115533872559316722110060036096 : Int) = (747667103847625907409024168765885032513774561263957840406584586620391593397353937318567376498320335999370034034989316126644948274465916786986565397533264066959355 : Int) * 7521927898325249833671777909655706500740222928708648264157052768839673267688198635235506954558124171247049012018701644802023383526474316649 * 29308065710179237901775200513093185995160046412490928024720628821772449089704274860336931289161714926936027212602574529100537571700745088891223200505290519740416 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogP6) / ((1 : Rat) - (q11EdgeS003G034082P05LogY ^ 2))))) = N3.frac (747667103847625907409024168765885032513774561263957840406584586620391593397353937318567376498320335999370034034989316126644948274465916786986565397533264066959355) (6770163179051403955310071318524525964881970721285404373710465257829435739721687492737831127796356148122222286111194716222224179062872115533872559316722110060036096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6770163179051403955310071318524525964881970721285404373710465257829435739721687492737831127796356148122222286111194716222224179062872115533872559316722110060036096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1227895485981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6770163179051403955310071318524525964881970721285404373710465257829435739721687492737831127796356148122222286111194716222224179062872115533872559316722110060036096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((747667103847625907409024168765885032513774561263957840406584586620391593397353937318567376498320335999370034034989316126644948274465916786986565397533264066959355 : Int) * 1227895485981 + (1 : Int) * 6770163179051403955310071318524525964881970721285404373710465257829435739721687492737831127796356148122222286111194716222224179062872115533872559316722110060036096) * (6770163179051403955310071318524525964881970721285404373710465257829435739721687492737831127796356148122222286111194716222224179062872115533872559316722110060036096 : Int) = (747667103853139538867358370145153252370012897612195298714092295856772898681605695322116606008889011946515881748544632016672371763286157653439638010259263565387771 : Int) * 6770163179051403955310071318524525964881970721285404373710465257829435739721687492737831127796356148122222286111194716222224179062872115533872559316722110060036096 * 1227895485981 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogP6) / ((1 : Rat) - (q11EdgeS003G034082P05LogY ^ 2))))) + ((q11EdgeS003G034082P05LogUp - q11EdgeS003G034082P05LogDown) / q11EdgeS003G034082P05LogDown)) = N3.frac (747667103853139538867358370145153252370012897612195298714092295856772898681605695322116606008889011946515881748544632016672371763286157653439638010259263565387771) (6770163179051403955310071318524525964881970721285404373710465257829435739721687492737831127796356148122222286111194716222224179062872115533872559316722110060036096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G034082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6770163179051403955310071318524525964881970721285404373710465257829435739721687492737831127796356148122222286111194716222224179062872115533872559316722110060036096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3228265370870305993704829844724905950966821060793592631201965931811063642369121309632220806024721216260062354140851362334358300715862329260765342386590056448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((747667103853139538867358370145153252370012897612195298714092295856772898681605695322116606008889011946515881748544632016672371763286157653439638010259263565387771 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 6770163179051403955310071318524525964881970721285404373710465257829435739721687492737831127796356148122222286111194716222224179062872115533872559316722110060036096) * (3228265370870305993704829844724905950966821060793592631201965931811063642369121309632220806024721216260062354140851362334358300715862329260765342386590056448000000000000000000000 : Int) = (2594178497001350584810099245864256436513706618567156511731595905558479393101191476870261548940343079138402508999298483693750173634162439932774811262324540845648261175011655011639 : Int) * 6770163179051403955310071318524525964881970721285404373710465257829435739721687492737831127796356148122222286111194716222224179062872115533872559316722110060036096 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogP6) / ((1 : Rat) - (q11EdgeS003G034082P05LogY ^ 2))))) + ((q11EdgeS003G034082P05LogUp - q11EdgeS003G034082P05LogDown) / q11EdgeS003G034082P05LogDown)) + ((q11EdgeS003G034082P05LogK : Rat) * L2.hi)) = N3.frac (2594178497001350584810099245864256436513706618567156511731595905558479393101191476870261548940343079138402508999298483693750173634162439932774811262324540845648261175011655011639) (3228265370870305993704829844724905950966821060793592631201965931811063642369121309632220806024721216260062354140851362334358300715862329260765342386590056448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3228265370870305993704829844724905950966821060793592631201965931811063642369121309632220806024721216260062354140851362334358300715862329260765342386590056448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (883548622648 : Int) * 3228265370870305993704829844724905950966821060793592631201965931811063642369121309632220806024721216260062354140851362334358300715862329260765342386590056448000000000000000000000 ≤ (2594178496998720913366675408896390094806020411497335486572618044841922795834863611907699403237772556413512607349148576731023965865662188367477507505312798499334766225996646986441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1867000265525387217205903432377093398859643206129029952567924471004614088010678916716297405920600696614671388585134983795340252121240044227954526006487631990001615979788910985216 rfl
  have hInt114 : (2594178496998720913366675408896390094806020411497335486572618044841922795834863611907699403237772556413512607349148576731023965865662188367477507505312798499334766225996646986441 : Int) * 1099511627776 < ((883548622648 : Int)+1) * 3228265370870305993704829844724905950966821060793592631201965931811063642369121309632220806024721216260062354140851362334358300715862329260765342386590056448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1361265105344918776498926412347812552107177854664562678634041460806449554358442392915923400104120519645390965555716378539018048594622285032810816380102424457998384020211089014783 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogP6) / ((1 : Rat) - (q11EdgeS003G034082P05LogY ^ 2))))) + ((q11EdgeS003G034082P05LogK : Rat) * L2.lo))) = N3.frac (883548622648) 1099511627776 := root129_rdn_cert (883548622648 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3228265370870305993704829844724905950966821060793592631201965931811063642369121309632220806024721216260062354140851362334358300715862329260765342386590056448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((883548622650 : Int)-1) * 3228265370870305993704829844724905950966821060793592631201965931811063642369121309632220806024721216260062354140851362334358300715862329260765342386590056448000000000000000000000 < (2594178497001350584810099245864256436513706618567156511731595905558479393101191476870261548940343079138402508999298483693750173634162439932774811262324540845648261175011655011639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1530089223930087698719439164272488553855136802872234138173308553125373044734979728076675188574774274095481713446332483620270128230908122223090384360957919729047217618945115684863 rfl
  have hInt118 : (2594178497001350584810099245864256436513706618567156511731595905558479393101191476870261548940343079138402508999298483693750173634162439932774811262324540845648261175011655011639 : Int) * 1099511627776 ≤ (883548622650 : Int) * 3228265370870305993704829844724905950966821060793592631201965931811063642369121309632220806024721216260062354140851362334358300715862329260765342386590056448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1698176146940218294985390680452417397111684257921358493028657378685690597634141581555545617449946942164580640694518878714088172484954207037674958025632136718952782381054884315136 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogP6) / ((1 : Rat) - (q11EdgeS003G034082P05LogY ^ 2))))) + ((q11EdgeS003G034082P05LogUp - q11EdgeS003G034082P05LogDown) / q11EdgeS003G034082P05LogDown)) + ((q11EdgeS003G034082P05LogK : Rat) * L2.hi))) = N3.frac (883548622650) 1099511627776 := root129_rup_cert (883548622650 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G034082P05LogPositive.lo = N3.frac (110443577831) (137438953472) := rfl
  have hBridge121 : q11EdgeS003G034082P05LogPositive.hi = N3.frac (441774311325) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (883548622648 : Int) * 137438953472 = (110443577831 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogP6) / ((1 : Rat) - (q11EdgeS003G034082P05LogY ^ 2))))) + ((q11EdgeS003G034082P05LogK : Rat) * L2.lo))) = q11EdgeS003G034082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (883548622650 : Int) * 549755813888 = (441774311325 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082P05LogY * q11EdgeS003G034082P05LogP6) / ((1 : Rat) - (q11EdgeS003G034082P05LogY ^ 2))))) + ((q11EdgeS003G034082P05LogUp - q11EdgeS003G034082P05LogDown) / q11EdgeS003G034082P05LogDown)) + ((q11EdgeS003G034082P05LogK : Rat) * L2.hi))) = q11EdgeS003G034082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G034082P05LogValue : QI := ⟨((110443577831 : Rat) / 137438953472), ((441774311325 : Rat) / 549755813888)⟩
theorem q11EdgeS003G034082P05LogValue_exact : logI q11EdgeS003G034082P05LogArgument = q11EdgeS003G034082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G034082P05LogArgument q11EdgeS003G034082P05LogK q11EdgeS003G034082P05LogPositive q11EdgeS003G034082P05LogValue q11EdgeS003G034082P05LogK_exact q11EdgeS003G034082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P05LogArgument = N3.frac (954925250149326084558438740933038552717529) (427541035936331745105434107061776506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (427541035936331745105434107061776506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427541035936331745105434107061776506249999 rfl
  have hInt7 : (0 : Int) * 427541035936331745105434107061776506250000 < (954925250149326084558438740933038552717529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 954925250149326084558438740933038552717528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G034082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082P05LogPositive.lo = N3.frac (110443577831) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G034082P05LogPositive.hi = N3.frac (441774311325) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G034082P05LogValue.lo = N3.frac (110443577831) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G034082P05LogValue.hi = N3.frac (441774311325) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (110443577831 : Int) * 137438953472 = (110443577831 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G034082P05LogPositive.lo = q11EdgeS003G034082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (441774311325 : Int) * 549755813888 = (441774311325 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G034082P05LogPositive.hi = q11EdgeS003G034082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G034082P05AtanMagnitude : Rat := ((927531349469181685477 : Rat) / 307588761012500000000)
def q11EdgeS003G034082P05AtanReduced : Rat := ((307588761012500000000 : Rat) / 927531349469181685477)
def q11EdgeS003G034082P05AtanRatio : Rat := ((302823694580818314523 : Rat) / 4017714158889226741908)
def q11EdgeS003G034082P05AtanDown : Rat := ((647441711 : Rat) / 8589934592)
def q11EdgeS003G034082P05AtanUp : Rat := ((82872539009 : Rat) / 1099511627776)
def q11EdgeS003G034082P05AtanIndex : Nat := 1
theorem q11EdgeS003G034082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G034082P05AtanArgument = q11EdgeS003G034082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G034082P05AtanArgument = N3.frac (927531349469181685477) (307588761012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (307588761012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307588761012499999999 rfl
  have hInt5 : (0 : Int) * 307588761012500000000 ≤ (927531349469181685477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 927531349469181685477 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G034082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G034082P05AtanMagnitude = N3.frac (927531349469181685477) (307588761012500000000) := rfl
  have hInt8 : (307588761012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (307588761012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (927531349469181685477 : Int) * 307588761012500000000 = (927531349469181685477 : Int) * 307588761012500000000 := rfl
  have hBridge11 : q11EdgeS003G034082P05AtanArgument = q11EdgeS003G034082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G034082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G034082P05AtanMagnitude = q11EdgeS003G034082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G034082P05AtanMagnitude = N3.frac (927531349469181685477) (307588761012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (307588761012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307588761012499999999 rfl
  have hInt5 : (1 : Int) * 307588761012500000000 < (927531349469181685477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 619942588456681685476 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G034082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (307588761012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (927531349469181685477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (927531349469181685477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 307588761012500000000 * (927531349469181685477 : Int) = (307588761012500000000 : Int) * 1 * (927531349469181685477 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G034082P05AtanMagnitude) = N3.frac (307588761012500000000) (927531349469181685477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G034082P05AtanReduced = N3.frac (307588761012500000000) (927531349469181685477) := rfl
  have hInt14 : (927531349469181685477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (927531349469181685477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (307588761012500000000 : Int) * 927531349469181685477 = (307588761012500000000 : Int) * 927531349469181685477 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G034082P05AtanMagnitude) = q11EdgeS003G034082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G034082P05AtanIndex_exact : atIdx q11EdgeS003G034082P05AtanReduced = q11EdgeS003G034082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G034082P05AtanReduced = N3.frac (307588761012500000000) (927531349469181685477) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (927531349469181685477 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 927531349469181685476 rfl
  have hInt12 : (1 : Int) * 927531349469181685477 ≤ (307588761012500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1533178738630818314523 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G034082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (927531349469181685477 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 927531349469181685476 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (307588761012500000000 : Int) * 8 < (3 : Int) * 927531349469181685477 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321883960307545056430 rfl
  have hBridge25 : q11EdgeS003G034082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G034082P05AtanIndex]
theorem q11EdgeS003G034082P05AtanRatio_exact : (q11EdgeS003G034082P05AtanReduced - (q11EdgeS003G034082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G034082P05AtanReduced * ((q11EdgeS003G034082P05AtanIndex : Rat) / 4)) = q11EdgeS003G034082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G034082P05AtanReduced = N3.frac (307588761012500000000) (927531349469181685477) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G034082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G034082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G034082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G034082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (927531349469181685477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3710125397876726741908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((307588761012500000000 : Int) * 4 - (1 : Int) * 927531349469181685477) * (3710125397876726741908 : Int) = (302823694580818314523 : Int) * 927531349469181685477 * 4 := rfl
  have hBridge16 : (q11EdgeS003G034082P05AtanReduced - ((q11EdgeS003G034082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (302823694580818314523) (3710125397876726741908) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (927531349469181685477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (927531349469181685477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (307588761012500000000 : Int) * (1 : Int) * (927531349469181685477 : Int) = (76897190253125000000 : Int) * 927531349469181685477 * 4 := rfl
  have hBridge22 : (q11EdgeS003G034082P05AtanReduced * ((q11EdgeS003G034082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (76897190253125000000) (927531349469181685477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (927531349469181685477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (927531349469181685477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 927531349469181685477 + (76897190253125000000 : Int) * 1) * (927531349469181685477 : Int) = (1004428539722306685477 : Int) * 1 * 927531349469181685477 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G034082P05AtanReduced * ((q11EdgeS003G034082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1004428539722306685477) (927531349469181685477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3710125397876726741908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (927531349469181685477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4017714158889226741908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1004428539722306685477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (302823694580818314523 : Int) * 927531349469181685477 * (4017714158889226741908 : Int) = (302823694580818314523 : Int) * 3710125397876726741908 * (1004428539722306685477 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082P05AtanReduced - ((q11EdgeS003G034082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082P05AtanReduced * ((q11EdgeS003G034082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (302823694580818314523) (4017714158889226741908) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G034082P05AtanRatio = N3.frac (302823694580818314523) (4017714158889226741908) := rfl
  have hInt35 : (4017714158889226741908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4017714158889226741908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (302823694580818314523 : Int) * 4017714158889226741908 = (302823694580818314523 : Int) * 4017714158889226741908 := rfl
  have hBridge38 : ((q11EdgeS003G034082P05AtanReduced - ((q11EdgeS003G034082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082P05AtanReduced * ((q11EdgeS003G034082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G034082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G034082P05AtanDown_exact : rdn q11EdgeS003G034082P05AtanRatio = q11EdgeS003G034082P05AtanDown := by
  have hBridge1 : q11EdgeS003G034082P05AtanRatio = N3.frac (302823694580818314523) (4017714158889226741908) := rfl
  have hInt2 : 0 < (4017714158889226741908 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (82872539008 : Int) * 4017714158889226741908 ≤ (302823694580818314523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2156461867568992643584 rfl
  have hInt4 : (302823694580818314523 : Int) * 1099511627776 < ((82872539008 : Int)+1) * 4017714158889226741908 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1861252291320234098323 rfl
  have hBridge5 : (rdn q11EdgeS003G034082P05AtanRatio) = N3.frac (82872539008) 1099511627776 := root129_rdn_cert (82872539008 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082P05AtanDown = N3.frac (647441711) (8589934592) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82872539008 : Int) * 8589934592 = (647441711 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G034082P05AtanRatio) = q11EdgeS003G034082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G034082P05AtanUp_exact : rup q11EdgeS003G034082P05AtanRatio = q11EdgeS003G034082P05AtanUp := by
  have hBridge1 : q11EdgeS003G034082P05AtanRatio = N3.frac (302823694580818314523) (4017714158889226741908) := rfl
  have hInt2 : 0 < (4017714158889226741908 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((82872539009 : Int)-1) * 4017714158889226741908 < (302823694580818314523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2156461867568992643583 rfl
  have hInt4 : (302823694580818314523 : Int) * 1099511627776 ≤ (82872539009 : Int) * 4017714158889226741908 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1861252291320234098324 rfl
  have hBridge5 : (rup q11EdgeS003G034082P05AtanRatio) = N3.frac (82872539009) 1099511627776 := root129_rup_cert (82872539009 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082P05AtanUp = N3.frac (82872539009) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82872539009 : Int) * 1099511627776 = (82872539009 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G034082P05AtanRatio) = q11EdgeS003G034082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G034082P05AtanH0 : Rat := ((1080645831531842726494049931487776985199966741935113538889537767185959578931099665096675890242424659251 : Rat) / (495 * 2 ^ 330))
def q11EdgeS003G034082P05AtanH1 : Rat := ((4874453663338363495345890577287953200658001674491808457953273252312790714507903149 : Rat) / (495 * 2 ^ 264))
def q11EdgeS003G034082P05AtanH2 : Rat := ((39611039599537943459960804205597642813608712139551334167219571 : Rat) / (495 * 2 ^ 198))
def q11EdgeS003G034082P05AtanH3 : Rat := ((536636722817701045024000447011447104556799 : Rat) / (693 * 2 ^ 132))
def q11EdgeS003G034082P05AtanH4 : Rat := ((807884112320936803415 : Rat) / (99 * 2 ^ 66))
def q11EdgeS003G034082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082P05AtanP1 : Rat := ((419180769142607521 : Rat) / (1 * 2 ^ 66))
def q11EdgeS003G034082P05AtanP2 : Rat := ((175712517218988021656264203045765441 : Rat) / (1 * 2 ^ 132))
def q11EdgeS003G034082P05AtanP3 : Rat := ((73655308115839066808931178196990251869401388088481761 : Rat) / (1 * 2 ^ 198))
def q11EdgeS003G034082P05AtanP4 : Rat := ((30874888707433162004101137497265463246401390908858172327711521589924481 : Rat) / (1 * 2 ^ 264))
def q11EdgeS003G034082P05AtanP5 : Rat := ((12942159595574240204698633476474727332532943516330692116728836526470386294582997812621601 : Rat) / (1 * 2 ^ 330))
def q11EdgeS003G034082P05AtanP6 : Rat := ((5425104413639188301907495560968424284484150665052529305489574478622087388944554226802897659997558029661121 : Rat) / (1 * 2 ^ 396))
theorem q11EdgeS003G034082P05AtanH6_exact : hsum (-q11EdgeS003G034082P05AtanDown ^ 2) 6 0 = q11EdgeS003G034082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G034082P05AtanDown = N3.frac (647441711) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (647441711 : Int) * (647441711 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (419180769142607521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P05AtanDown ^ 2) = (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) := pow_two q11EdgeS003G034082P05AtanDown
  have hBridge8 : (q11EdgeS003G034082P05AtanDown ^ 2) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P05AtanDown ^ 2)) = N3.frac (-419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G034082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G034082P05AtanH5_exact : hsum (-q11EdgeS003G034082P05AtanDown ^ 2) 5 1 = q11EdgeS003G034082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G034082P05AtanDown = N3.frac (647441711) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (647441711 : Int) * (647441711 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (419180769142607521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P05AtanDown ^ 2) = (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) := pow_two q11EdgeS003G034082P05AtanDown
  have hBridge8 : (q11EdgeS003G034082P05AtanDown ^ 2) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P05AtanDown ^ 2)) = N3.frac (-419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-419180769142607521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P05AtanDown ^ 2)) * q11EdgeS003G034082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082P05AtanDown ^ 2)) * q11EdgeS003G034082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082P05AtanDown ^ 2)) * q11EdgeS003G034082P05AtanH6)) = q11EdgeS003G034082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P05AtanDown ^ 2) 5 0 q11EdgeS003G034082P05AtanH6 q11EdgeS003G034082P05AtanH5 q11EdgeS003G034082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_82368a0d37e34367 : q11EdgeS003G034082P05AtanH4 = N3.frac (807884112320936803415) (((99 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS003G034082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P05AtanH4_exact : hsum (-q11EdgeS003G034082P05AtanDown ^ 2) 4 2 = q11EdgeS003G034082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G034082P05AtanDown = N3.frac (647441711) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (647441711 : Int) * (647441711 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (419180769142607521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P05AtanDown ^ 2) = (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) := pow_two q11EdgeS003G034082P05AtanDown
  have hBridge8 : (q11EdgeS003G034082P05AtanDown ^ 2) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P05AtanDown ^ 2)) = N3.frac (-419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P05AtanH4 = N3.frac (807884112320936803415) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_82368a0d37e34367
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-419180769142607521 : Int) * (1 : Int) * (((11 * 2 ^ 66 : Nat) : Int) : Int) = (-419180769142607521 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P05AtanDown ^ 2)) * q11EdgeS003G034082P05AtanH5) = N3.frac (-419180769142607521) (((11 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 66 : Nat) : Int) + (-419180769142607521 : Int) * 9) * (((99 * 2 ^ 66 : Nat) : Int) : Int) = (807884112320936803415 : Int) * 9 * ((11 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082P05AtanDown ^ 2)) * q11EdgeS003G034082P05AtanH5)) = N3.frac (807884112320936803415) (((99 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (807884112320936803415 : Int) * ((99 * 2 ^ 66 : Nat) : Int) = (807884112320936803415 : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082P05AtanDown ^ 2)) * q11EdgeS003G034082P05AtanH5)) = q11EdgeS003G034082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P05AtanDown ^ 2) 4 1 q11EdgeS003G034082P05AtanH5 q11EdgeS003G034082P05AtanH4 q11EdgeS003G034082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9d70e5666feb5fee : q11EdgeS003G034082P05AtanH3 = N3.frac (536636722817701045024000447011447104556799) (((693 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS003G034082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P05AtanH3_exact : hsum (-q11EdgeS003G034082P05AtanDown ^ 2) 3 3 = q11EdgeS003G034082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G034082P05AtanDown = N3.frac (647441711) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (647441711 : Int) * (647441711 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (419180769142607521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P05AtanDown ^ 2) = (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) := pow_two q11EdgeS003G034082P05AtanDown
  have hBridge8 : (q11EdgeS003G034082P05AtanDown ^ 2) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P05AtanDown ^ 2)) = N3.frac (-419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P05AtanH3 = N3.frac (536636722817701045024000447011447104556799) (((693 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_9d70e5666feb5fee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P05AtanH4 = N3.frac (807884112320936803415) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_82368a0d37e34367
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-419180769142607521 : Int) * (807884112320936803415 : Int) * (((99 * 2 ^ 132 : Nat) : Int) : Int) = (-338649483580783014569275880067677484215 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P05AtanDown ^ 2)) * q11EdgeS003G034082P05AtanH4) = N3.frac (-338649483580783014569275880067677484215) (((99 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 132 : Nat) : Int) + (-338649483580783014569275880067677484215 : Int) * 7) * (((693 * 2 ^ 132 : Nat) : Int) : Int) = (536636722817701045024000447011447104556799 : Int) * 7 * ((99 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082P05AtanDown ^ 2)) * q11EdgeS003G034082P05AtanH4)) = N3.frac (536636722817701045024000447011447104556799) (((693 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (536636722817701045024000447011447104556799 : Int) * ((693 * 2 ^ 132 : Nat) : Int) = (536636722817701045024000447011447104556799 : Int) * ((693 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082P05AtanDown ^ 2)) * q11EdgeS003G034082P05AtanH4)) = q11EdgeS003G034082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P05AtanDown ^ 2) 3 2 q11EdgeS003G034082P05AtanH4 q11EdgeS003G034082P05AtanH3 q11EdgeS003G034082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1f9b45f5e058d196 : q11EdgeS003G034082P05AtanH2 = N3.frac (39611039599537943459960804205597642813608712139551334167219571) (((495 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS003G034082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P05AtanH2_exact : hsum (-q11EdgeS003G034082P05AtanDown ^ 2) 2 4 = q11EdgeS003G034082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G034082P05AtanDown = N3.frac (647441711) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (647441711 : Int) * (647441711 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (419180769142607521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P05AtanDown ^ 2) = (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) := pow_two q11EdgeS003G034082P05AtanDown
  have hBridge8 : (q11EdgeS003G034082P05AtanDown ^ 2) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P05AtanDown ^ 2)) = N3.frac (-419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P05AtanH2 = N3.frac (39611039599537943459960804205597642813608712139551334167219571) (((495 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_1f9b45f5e058d196
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P05AtanH3 = N3.frac (536636722817701045024000447011447104556799) (((693 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_9d70e5666feb5fee
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-419180769142607521 : Int) * (536636722817701045024000447011447104556799 : Int) * (((99 * 2 ^ 198 : Nat) : Int) : Int) = (-32135399174413171940551515969226319763162391314557701297897 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((693 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P05AtanDown ^ 2)) * q11EdgeS003G034082P05AtanH3) = N3.frac (-32135399174413171940551515969226319763162391314557701297897) (((99 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 198 : Nat) : Int) + (-32135399174413171940551515969226319763162391314557701297897 : Int) * 5) * (((495 * 2 ^ 198 : Nat) : Int) : Int) = (39611039599537943459960804205597642813608712139551334167219571 : Int) * 5 * ((99 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082P05AtanDown ^ 2)) * q11EdgeS003G034082P05AtanH3)) = N3.frac (39611039599537943459960804205597642813608712139551334167219571) (((495 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (39611039599537943459960804205597642813608712139551334167219571 : Int) * ((495 * 2 ^ 198 : Nat) : Int) = (39611039599537943459960804205597642813608712139551334167219571 : Int) * ((495 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082P05AtanDown ^ 2)) * q11EdgeS003G034082P05AtanH3)) = q11EdgeS003G034082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P05AtanDown ^ 2) 2 3 q11EdgeS003G034082P05AtanH3 q11EdgeS003G034082P05AtanH2 q11EdgeS003G034082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6550470b4d2836a1 : q11EdgeS003G034082P05AtanH1 = N3.frac (4874453663338363495345890577287953200658001674491808457953273252312790714507903149) (((495 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS003G034082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P05AtanH1_exact : hsum (-q11EdgeS003G034082P05AtanDown ^ 2) 1 5 = q11EdgeS003G034082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G034082P05AtanDown = N3.frac (647441711) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (647441711 : Int) * (647441711 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (419180769142607521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P05AtanDown ^ 2) = (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) := pow_two q11EdgeS003G034082P05AtanDown
  have hBridge8 : (q11EdgeS003G034082P05AtanDown ^ 2) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P05AtanDown ^ 2)) = N3.frac (-419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P05AtanH1 = N3.frac (4874453663338363495345890577287953200658001674491808457953273252312790714507903149) (((495 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_6550470b4d2836a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P05AtanH2 = N3.frac (39611039599537943459960804205597642813608712139551334167219571) (((495 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_1f9b45f5e058d196
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-419180769142607521 : Int) * (39611039599537943459960804205597642813608712139551334167219571 : Int) * (((495 * 2 ^ 264 : Nat) : Int) : Int) = (-16604186045872599345747829479024027064122477784848967073415096181459881482993491 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((495 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P05AtanDown ^ 2)) * q11EdgeS003G034082P05AtanH2) = N3.frac (-16604186045872599345747829479024027064122477784848967073415096181459881482993491) (((495 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 264 : Nat) : Int) + (-16604186045872599345747829479024027064122477784848967073415096181459881482993491 : Int) * 3) * (((495 * 2 ^ 264 : Nat) : Int) : Int) = (4874453663338363495345890577287953200658001674491808457953273252312790714507903149 : Int) * 3 * ((495 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082P05AtanDown ^ 2)) * q11EdgeS003G034082P05AtanH2)) = N3.frac (4874453663338363495345890577287953200658001674491808457953273252312790714507903149) (((495 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (4874453663338363495345890577287953200658001674491808457953273252312790714507903149 : Int) * ((495 * 2 ^ 264 : Nat) : Int) = (4874453663338363495345890577287953200658001674491808457953273252312790714507903149 : Int) * ((495 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082P05AtanDown ^ 2)) * q11EdgeS003G034082P05AtanH2)) = q11EdgeS003G034082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P05AtanDown ^ 2) 1 4 q11EdgeS003G034082P05AtanH2 q11EdgeS003G034082P05AtanH1 q11EdgeS003G034082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0e8d30d82a06669e : q11EdgeS003G034082P05AtanH0 = N3.frac (1080645831531842726494049931487776985199966741935113538889537767185959578931099665096675890242424659251) (((495 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS003G034082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P05AtanH0_exact : hsum (-q11EdgeS003G034082P05AtanDown ^ 2) 0 6 = q11EdgeS003G034082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G034082P05AtanDown = N3.frac (647441711) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (647441711 : Int) * (647441711 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (419180769142607521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P05AtanDown ^ 2) = (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) := pow_two q11EdgeS003G034082P05AtanDown
  have hBridge8 : (q11EdgeS003G034082P05AtanDown ^ 2) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P05AtanDown ^ 2)) = N3.frac (-419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P05AtanH0 = N3.frac (1080645831531842726494049931487776985199966741935113538889537767185959578931099665096675890242424659251) (((495 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_0e8d30d82a06669e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P05AtanH1 = N3.frac (4874453663338363495345890577287953200658001674491808457953273252312790714507903149) (((495 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_6550470b4d2836a1
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-419180769142607521 : Int) * (4874453663338363495345890577287953200658001674491808457953273252312790714507903149 : Int) * (((495 * 2 ^ 330 : Nat) : Int) : Int) = (-2043277235748176070338670935445590649852126357026617141218682986967155672591416898963132383986983629 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((495 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P05AtanDown ^ 2)) * q11EdgeS003G034082P05AtanH1) = N3.frac (-2043277235748176070338670935445590649852126357026617141218682986967155672591416898963132383986983629) (((495 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 330 : Nat) : Int) + (-2043277235748176070338670935445590649852126357026617141218682986967155672591416898963132383986983629 : Int) * 1) * (((495 * 2 ^ 330 : Nat) : Int) : Int) = (1080645831531842726494049931487776985199966741935113538889537767185959578931099665096675890242424659251 : Int) * 1 * ((495 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082P05AtanDown ^ 2)) * q11EdgeS003G034082P05AtanH1)) = N3.frac (1080645831531842726494049931487776985199966741935113538889537767185959578931099665096675890242424659251) (((495 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1080645831531842726494049931487776985199966741935113538889537767185959578931099665096675890242424659251 : Int) * ((495 * 2 ^ 330 : Nat) : Int) = (1080645831531842726494049931487776985199966741935113538889537767185959578931099665096675890242424659251 : Int) * ((495 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082P05AtanDown ^ 2)) * q11EdgeS003G034082P05AtanH1)) = q11EdgeS003G034082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P05AtanDown ^ 2) 0 5 q11EdgeS003G034082P05AtanH1 q11EdgeS003G034082P05AtanH0 q11EdgeS003G034082P05AtanH1_exact hBridge33
theorem q11EdgeS003G034082P05AtanP0_exact : (q11EdgeS003G034082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G034082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G034082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_84cf400d4a9bbd15 : q11EdgeS003G034082P05AtanP1 = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS003G034082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P05AtanP1_exact : (q11EdgeS003G034082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G034082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G034082P05AtanP1 = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_84cf400d4a9bbd15
  have hBridge2 : q11EdgeS003G034082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082P05AtanDown = N3.frac (647441711) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (647441711 : Int) * (647441711 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (419180769142607521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P05AtanDown ^ 2) = (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) := pow_two q11EdgeS003G034082P05AtanDown
  have hBridge10 : (q11EdgeS003G034082P05AtanDown ^ 2) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (419180769142607521 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (419180769142607521 : Int) * 1 * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P05AtanP0 * (q11EdgeS003G034082P05AtanDown ^ 2)) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (419180769142607521 : Int) * ((1 * 2 ^ 66 : Nat) : Int) = (419180769142607521 : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P05AtanP0 * (q11EdgeS003G034082P05AtanDown ^ 2)) = q11EdgeS003G034082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P05AtanDown ^ 2) 0 q11EdgeS003G034082P05AtanP0 q11EdgeS003G034082P05AtanP1 q11EdgeS003G034082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7e718eba89c3238c : q11EdgeS003G034082P05AtanP2 = N3.frac (175712517218988021656264203045765441) (((1 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS003G034082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P05AtanP2_exact : (q11EdgeS003G034082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G034082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G034082P05AtanP2 = N3.frac (175712517218988021656264203045765441) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_7e718eba89c3238c
  have hBridge2 : q11EdgeS003G034082P05AtanP1 = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_84cf400d4a9bbd15
  have hBridge3 : q11EdgeS003G034082P05AtanDown = N3.frac (647441711) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (647441711 : Int) * (647441711 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (419180769142607521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P05AtanDown ^ 2) = (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) := pow_two q11EdgeS003G034082P05AtanDown
  have hBridge10 : (q11EdgeS003G034082P05AtanDown ^ 2) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (419180769142607521 : Int) * (419180769142607521 : Int) * (((1 * 2 ^ 132 : Nat) : Int) : Int) = (175712517218988021656264203045765441 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P05AtanP1 * (q11EdgeS003G034082P05AtanDown ^ 2)) = N3.frac (175712517218988021656264203045765441) (((1 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (175712517218988021656264203045765441 : Int) * ((1 * 2 ^ 132 : Nat) : Int) = (175712517218988021656264203045765441 : Int) * ((1 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P05AtanP1 * (q11EdgeS003G034082P05AtanDown ^ 2)) = q11EdgeS003G034082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P05AtanDown ^ 2) 1 q11EdgeS003G034082P05AtanP1 q11EdgeS003G034082P05AtanP2 q11EdgeS003G034082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1f3d579d0417d3e4 : q11EdgeS003G034082P05AtanP3 = N3.frac (73655308115839066808931178196990251869401388088481761) (((1 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS003G034082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P05AtanP3_exact : (q11EdgeS003G034082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G034082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G034082P05AtanP3 = N3.frac (73655308115839066808931178196990251869401388088481761) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_1f3d579d0417d3e4
  have hBridge2 : q11EdgeS003G034082P05AtanP2 = N3.frac (175712517218988021656264203045765441) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_7e718eba89c3238c
  have hBridge3 : q11EdgeS003G034082P05AtanDown = N3.frac (647441711) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (647441711 : Int) * (647441711 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (419180769142607521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P05AtanDown ^ 2) = (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) := pow_two q11EdgeS003G034082P05AtanDown
  have hBridge10 : (q11EdgeS003G034082P05AtanDown ^ 2) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (175712517218988021656264203045765441 : Int) * (419180769142607521 : Int) * (((1 * 2 ^ 198 : Nat) : Int) : Int) = (73655308115839066808931178196990251869401388088481761 : Int) * ((1 * 2 ^ 132 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P05AtanP2 * (q11EdgeS003G034082P05AtanDown ^ 2)) = N3.frac (73655308115839066808931178196990251869401388088481761) (((1 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73655308115839066808931178196990251869401388088481761 : Int) * ((1 * 2 ^ 198 : Nat) : Int) = (73655308115839066808931178196990251869401388088481761 : Int) * ((1 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P05AtanP2 * (q11EdgeS003G034082P05AtanDown ^ 2)) = q11EdgeS003G034082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P05AtanDown ^ 2) 2 q11EdgeS003G034082P05AtanP2 q11EdgeS003G034082P05AtanP3 q11EdgeS003G034082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6070855ab4e05878 : q11EdgeS003G034082P05AtanP4 = N3.frac (30874888707433162004101137497265463246401390908858172327711521589924481) (((1 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS003G034082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P05AtanP4_exact : (q11EdgeS003G034082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G034082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G034082P05AtanP4 = N3.frac (30874888707433162004101137497265463246401390908858172327711521589924481) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_6070855ab4e05878
  have hBridge2 : q11EdgeS003G034082P05AtanP3 = N3.frac (73655308115839066808931178196990251869401388088481761) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_1f3d579d0417d3e4
  have hBridge3 : q11EdgeS003G034082P05AtanDown = N3.frac (647441711) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (647441711 : Int) * (647441711 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (419180769142607521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P05AtanDown ^ 2) = (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) := pow_two q11EdgeS003G034082P05AtanDown
  have hBridge10 : (q11EdgeS003G034082P05AtanDown ^ 2) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73655308115839066808931178196990251869401388088481761 : Int) * (419180769142607521 : Int) * (((1 * 2 ^ 264 : Nat) : Int) : Int) = (30874888707433162004101137497265463246401390908858172327711521589924481 : Int) * ((1 * 2 ^ 198 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P05AtanP3 * (q11EdgeS003G034082P05AtanDown ^ 2)) = N3.frac (30874888707433162004101137497265463246401390908858172327711521589924481) (((1 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30874888707433162004101137497265463246401390908858172327711521589924481 : Int) * ((1 * 2 ^ 264 : Nat) : Int) = (30874888707433162004101137497265463246401390908858172327711521589924481 : Int) * ((1 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P05AtanP3 * (q11EdgeS003G034082P05AtanDown ^ 2)) = q11EdgeS003G034082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P05AtanDown ^ 2) 3 q11EdgeS003G034082P05AtanP3 q11EdgeS003G034082P05AtanP4 q11EdgeS003G034082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7055676745bacb69 : q11EdgeS003G034082P05AtanP5 = N3.frac (12942159595574240204698633476474727332532943516330692116728836526470386294582997812621601) (((1 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS003G034082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P05AtanP5_exact : (q11EdgeS003G034082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G034082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G034082P05AtanP5 = N3.frac (12942159595574240204698633476474727332532943516330692116728836526470386294582997812621601) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_7055676745bacb69
  have hBridge2 : q11EdgeS003G034082P05AtanP4 = N3.frac (30874888707433162004101137497265463246401390908858172327711521589924481) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_6070855ab4e05878
  have hBridge3 : q11EdgeS003G034082P05AtanDown = N3.frac (647441711) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (647441711 : Int) * (647441711 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (419180769142607521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P05AtanDown ^ 2) = (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) := pow_two q11EdgeS003G034082P05AtanDown
  have hBridge10 : (q11EdgeS003G034082P05AtanDown ^ 2) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30874888707433162004101137497265463246401390908858172327711521589924481 : Int) * (419180769142607521 : Int) * (((1 * 2 ^ 330 : Nat) : Int) : Int) = (12942159595574240204698633476474727332532943516330692116728836526470386294582997812621601 : Int) * ((1 * 2 ^ 264 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P05AtanP4 * (q11EdgeS003G034082P05AtanDown ^ 2)) = N3.frac (12942159595574240204698633476474727332532943516330692116728836526470386294582997812621601) (((1 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12942159595574240204698633476474727332532943516330692116728836526470386294582997812621601 : Int) * ((1 * 2 ^ 330 : Nat) : Int) = (12942159595574240204698633476474727332532943516330692116728836526470386294582997812621601 : Int) * ((1 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P05AtanP4 * (q11EdgeS003G034082P05AtanDown ^ 2)) = q11EdgeS003G034082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P05AtanDown ^ 2) 4 q11EdgeS003G034082P05AtanP4 q11EdgeS003G034082P05AtanP5 q11EdgeS003G034082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fa485dca745cfff6 : q11EdgeS003G034082P05AtanP6 = N3.frac (5425104413639188301907495560968424284484150665052529305489574478622087388944554226802897659997558029661121) (((1 * 2 ^ 396 : Nat) : Int)) := by simp only [q11EdgeS003G034082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P05AtanP6_exact : (q11EdgeS003G034082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G034082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G034082P05AtanP6 = N3.frac (5425104413639188301907495560968424284484150665052529305489574478622087388944554226802897659997558029661121) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_fa485dca745cfff6
  have hBridge2 : q11EdgeS003G034082P05AtanP5 = N3.frac (12942159595574240204698633476474727332532943516330692116728836526470386294582997812621601) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_7055676745bacb69
  have hBridge3 : q11EdgeS003G034082P05AtanDown = N3.frac (647441711) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (647441711 : Int) * (647441711 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (419180769142607521 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P05AtanDown ^ 2) = (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanDown) := pow_two q11EdgeS003G034082P05AtanDown
  have hBridge10 : (q11EdgeS003G034082P05AtanDown ^ 2) = N3.frac (419180769142607521) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12942159595574240204698633476474727332532943516330692116728836526470386294582997812621601 : Int) * (419180769142607521 : Int) * (((1 * 2 ^ 396 : Nat) : Int) : Int) = (5425104413639188301907495560968424284484150665052529305489574478622087388944554226802897659997558029661121 : Int) * ((1 * 2 ^ 330 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P05AtanP5 * (q11EdgeS003G034082P05AtanDown ^ 2)) = N3.frac (5425104413639188301907495560968424284484150665052529305489574478622087388944554226802897659997558029661121) (((1 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5425104413639188301907495560968424284484150665052529305489574478622087388944554226802897659997558029661121 : Int) * ((1 * 2 ^ 396 : Nat) : Int) = (5425104413639188301907495560968424284484150665052529305489574478622087388944554226802897659997558029661121 : Int) * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P05AtanP5 * (q11EdgeS003G034082P05AtanDown ^ 2)) = q11EdgeS003G034082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P05AtanDown ^ 2) 5 q11EdgeS003G034082P05AtanP5 q11EdgeS003G034082P05AtanP6 q11EdgeS003G034082P05AtanP5_exact hBridge19
def q11EdgeS003G034082P05AtanSeries : QI := ⟨((671130728257049587089157543833653002179549000912088236194691384338961835564110561343053254099526674787577744095027858979164627789407 : Rat) / (6435 * 2 ^ 429)), ((671130728265166725519614175998778231908725394985251619270832002880329387715588010377249634595455106709403185171857039944009721190817 : Rat) / (6435 * 2 ^ 429))⟩
def q11EdgeS003G034082P05AtanShifted : QI := ⟨((272426723683805427002556271972540703209467103891331809153741266569630112530714289035053299587794497709191709020263823698586187383662698563407872559 : Rat) / (613689422607421875 * 2 ^ 429)), ((272426723684579537648641893009718044036509062638063007150620280691773946817661490299954600839364019880792782893794146646078959089666520125671308753 : Rat) / (613689422607421875 * 2 ^ 429))⟩
def q11EdgeS003G034082P05AtanPositive : QI := ⟨((1063973854432893740355448772784536547332287408221950172459989109449693892817156160635407414123286000966505246971653683001082647583673761509338677807 : Rat) / (613689422607421875 * 2 ^ 429)), ((1063973854433667851005788288980879137893584941975872252098163907706712876750200076897899516641461186648491413414363573806569668739058608382290001361 : Rat) / (613689422607421875 * 2 ^ 429))⟩
def q11EdgeS003G034082P05AtanValue : QI := ⟨((1375035797577 : Rat) / 1099511627776), ((1375035797579 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_76fd35ac8f94e286 : q11EdgeS003G034082P05AtanSeries.lo = N3.frac (671130728257049587089157543833653002179549000912088236194691384338961835564110561343053254099526674787577744095027858979164627789407) (((6435 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G034082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ce6ab613f2a4a6e : q11EdgeS003G034082P05AtanSeries.hi = N3.frac (671130728265166725519614175998778231908725394985251619270832002880329387715588010377249634595455106709403185171857039944009721190817) (((6435 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G034082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P05AtanSeries_exact : atser q11EdgeS003G034082P05AtanRatio = q11EdgeS003G034082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G034082P05AtanRatio q11EdgeS003G034082P05AtanDown q11EdgeS003G034082P05AtanUp q11EdgeS003G034082P05AtanH0 q11EdgeS003G034082P05AtanP6 q11EdgeS003G034082P05AtanSeries
    q11EdgeS003G034082P05AtanDown_exact q11EdgeS003G034082P05AtanUp_exact q11EdgeS003G034082P05AtanH0_exact q11EdgeS003G034082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P05AtanDown = N3.frac (647441711) (8589934592) := rfl
  have hBridge5 : q11EdgeS003G034082P05AtanUp = N3.frac (82872539009) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G034082P05AtanH0 = N3.frac (1080645831531842726494049931487776985199966741935113538889537767185959578931099665096675890242424659251) (((495 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_0e8d30d82a06669e
  have hBridge7 : q11EdgeS003G034082P05AtanP6 = N3.frac (5425104413639188301907495560968424284484150665052529305489574478622087388944554226802897659997558029661121) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_fa485dca745cfff6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt10 : (0 : Int) * 8589934592 ≤ (647441711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 647441711 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G034082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (647441711 : Int) * (1080645831531842726494049931487776985199966741935113538889537767185959578931099665096675890242424659251 : Int) * (((495 * 2 ^ 363 : Nat) : Int) : Int) = (699655186151994005824212718961879106884288144541565360597907371985997324959990718281718818791003626174059418461 : Int) * 8589934592 * ((495 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanH0) = N3.frac (699655186151994005824212718961879106884288144541565360597907371985997324959990718281718818791003626174059418461) (((495 * 2 ^ 363 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (647441711 : Int) * (5425104413639188301907495560968424284484150665052529305489574478622087388944554226802897659997558029661121 : Int) * (((1 * 2 ^ 429 : Nat) : Int) : Int) = (3512438883920207810838173489718301435720369258963397478423811793101017181489784672733550120746715226545584930418031 : Int) * 8589934592 * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanP6) = N3.frac (3512438883920207810838173489718301435720369258963397478423811793101017181489784672733550120746715226545584930418031) (((1 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3512438883920207810838173489718301435720369258963397478423811793101017181489784672733550120746715226545584930418031 : Int) * 1 * (((13 * 2 ^ 429 : Nat) : Int) : Int) = (3512438883920207810838173489718301435720369258963397478423811793101017181489784672733550120746715226545584930418031 : Int) * ((1 * 2 ^ 429 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanP6) / (13 : Rat)) = N3.frac (3512438883920207810838173489718301435720369258963397478423811793101017181489784672733550120746715226545584930418031) (((13 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((699655186151994005824212718961879106884288144541565360597907371985997324959990718281718818791003626174059418461 : Int) * ((13 * 2 ^ 429 : Nat) : Int) - (3512438883920207810838173489718301435720369258963397478423811793101017181489784672733550120746715226545584930418031 : Int) * ((495 * 2 ^ 363 : Nat) : Int)) * (((6435 * 2 ^ 429 : Nat) : Int) : Int) = (671130728257049587089157543833653002179549000912088236194691384338961835564110561343053254099526674787577744095027858979164627789407 : Int) * ((495 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanH0) - ((q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanP6) / (13 : Rat))) = N3.frac (671130728257049587089157543833653002179549000912088236194691384338961835564110561343053254099526674787577744095027858979164627789407) (((6435 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((699655186151994005824212718961879106884288144541565360597907371985997324959990718281718818791003626174059418461 : Int) * ((13 * 2 ^ 429 : Nat) : Int) + (3512438883920207810838173489718301435720369258963397478423811793101017181489784672733550120746715226545584930418031 : Int) * ((495 * 2 ^ 363 : Nat) : Int)) * (((6435 * 2 ^ 429 : Nat) : Int) : Int) = (671130728257053064403652624839385731971303822030509599360257758102465475137785731350062928986352681002197283343102139108245741640097 : Int) * ((495 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanH0) + ((q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanP6) / (13 : Rat))) = N3.frac (671130728257053064403652624839385731971303822030509599360257758102465475137785731350062928986352681002197283343102139108245741640097) (((6435 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((82872539009 : Int) * 8589934592 - (647441711 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge43 : (q11EdgeS003G034082P05AtanUp - q11EdgeS003G034082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((671130728257053064403652624839385731971303822030509599360257758102465475137785731350062928986352681002197283343102139108245741640097 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 429 : Nat) : Int) : Int) = (671130728265166725519614175998778231908725394985251619270832002880329387715588010377249634595455106709403185171857039944009721190817 : Int) * ((6435 * 2 ^ 429 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanH0) + ((q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G034082P05AtanUp - q11EdgeS003G034082P05AtanDown)) = N3.frac (671130728265166725519614175998778231908725394985251619270832002880329387715588010377249634595455106709403185171857039944009721190817) (((6435 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G034082P05AtanSeries.lo = N3.frac (671130728257049587089157543833653002179549000912088236194691384338961835564110561343053254099526674787577744095027858979164627789407) (((6435 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_76fd35ac8f94e286
  have hBridge52 : q11EdgeS003G034082P05AtanSeries.hi = N3.frac (671130728265166725519614175998778231908725394985251619270832002880329387715588010377249634595455106709403185171857039944009721190817) (((6435 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_1ce6ab613f2a4a6e
  have hInt53 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (671130728257049587089157543833653002179549000912088236194691384338961835564110561343053254099526674787577744095027858979164627789407 : Int) * ((6435 * 2 ^ 429 : Nat) : Int) = (671130728257049587089157543833653002179549000912088236194691384338961835564110561343053254099526674787577744095027858979164627789407 : Int) * ((6435 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanH0) - ((q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanP6) / (13 : Rat))) = q11EdgeS003G034082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (671130728265166725519614175998778231908725394985251619270832002880329387715588010377249634595455106709403185171857039944009721190817 : Int) * ((6435 * 2 ^ 429 : Nat) : Int) = (671130728265166725519614175998778231908725394985251619270832002880329387715588010377249634595455106709403185171857039944009721190817 : Int) * ((6435 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanH0) + ((q11EdgeS003G034082P05AtanDown * q11EdgeS003G034082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G034082P05AtanUp - q11EdgeS003G034082P05AtanDown)) = q11EdgeS003G034082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5ac0b89f937e7e5f : q11EdgeS003G034082P05AtanShifted.lo = N3.frac (272426723683805427002556271972540703209467103891331809153741266569630112530714289035053299587794497709191709020263823698586187383662698563407872559) (((613689422607421875 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G034082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f2b9939ff8a37bc : q11EdgeS003G034082P05AtanShifted.hi = N3.frac (272426723684579537648641893009718044036509062638063007150620280691773946817661490299954600839364019880792782893794146646078959089666520125671308753) (((613689422607421875 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G034082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P05AtanShifted_exact : atanS q11EdgeS003G034082P05AtanReduced = q11EdgeS003G034082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G034082P05AtanReduced q11EdgeS003G034082P05AtanRatio q11EdgeS003G034082P05AtanIndex q11EdgeS003G034082P05AtanSeries q11EdgeS003G034082P05AtanShifted
    q11EdgeS003G034082P05AtanIndex_exact q11EdgeS003G034082P05AtanRatio_exact q11EdgeS003G034082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G034082P05AtanSeries.lo = N3.frac (671130728257049587089157543833653002179549000912088236194691384338961835564110561343053254099526674787577744095027858979164627789407) (((6435 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_76fd35ac8f94e286
  have hBridge9 : q11EdgeS003G034082P05AtanSeries.hi = N3.frac (671130728265166725519614175998778231908725394985251619270832002880329387715588010377249634595455106709403185171857039944009721190817) (((6435 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_1ce6ab613f2a4a6e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 429 : Nat) : Int) + (671130728257049587089157543833653002179549000912088236194691384338961835564110561343053254099526674787577744095027858979164627789407 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 429 : Nat) : Int) : Int) = (272426723683805427002556271972540703209467103891331809153741266569630112530714289035053299587794497709191709020263823698586187383662698563407872559 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G034082P05AtanSeries.lo) = N3.frac (272426723683805427002556271972540703209467103891331809153741266569630112530714289035053299587794497709191709020263823698586187383662698563407872559) (((613689422607421875 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 429 : Nat) : Int) + (671130728265166725519614175998778231908725394985251619270832002880329387715588010377249634595455106709403185171857039944009721190817 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 429 : Nat) : Int) : Int) = (272426723684579537648641893009718044036509062638063007150620280691773946817661490299954600839364019880792782893794146646078959089666520125671308753 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G034082P05AtanSeries.hi) = N3.frac (272426723684579537648641893009718044036509062638063007150620280691773946817661490299954600839364019880792782893794146646078959089666520125671308753) (((613689422607421875 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G034082P05AtanShifted.lo = N3.frac (272426723683805427002556271972540703209467103891331809153741266569630112530714289035053299587794497709191709020263823698586187383662698563407872559) (((613689422607421875 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_5ac0b89f937e7e5f
  have hBridge21 : q11EdgeS003G034082P05AtanShifted.hi = N3.frac (272426723684579537648641893009718044036509062638063007150620280691773946817661490299954600839364019880792782893794146646078959089666520125671308753) (((613689422607421875 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_6f2b9939ff8a37bc
  have hInt22 : (((613689422607421875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (272426723683805427002556271972540703209467103891331809153741266569630112530714289035053299587794497709191709020263823698586187383662698563407872559 : Int) * ((613689422607421875 * 2 ^ 429 : Nat) : Int) = (272426723683805427002556271972540703209467103891331809153741266569630112530714289035053299587794497709191709020263823698586187383662698563407872559 : Int) * ((613689422607421875 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G034082P05AtanSeries.lo) = q11EdgeS003G034082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (272426723684579537648641893009718044036509062638063007150620280691773946817661490299954600839364019880792782893794146646078959089666520125671308753 : Int) * ((613689422607421875 * 2 ^ 429 : Nat) : Int) = (272426723684579537648641893009718044036509062638063007150620280691773946817661490299954600839364019880792782893794146646078959089666520125671308753 : Int) * ((613689422607421875 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G034082P05AtanSeries.hi) = q11EdgeS003G034082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G034082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d36b9ad8633b3a5c : q11EdgeS003G034082P05AtanPositive.lo = N3.frac (1063973854432893740355448772784536547332287408221950172459989109449693892817156160635407414123286000966505246971653683001082647583673761509338677807) (((613689422607421875 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G034082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33ba21e0a6548957 : q11EdgeS003G034082P05AtanPositive.hi = N3.frac (1063973854433667851005788288980879137893584941975872252098163907706712876750200076897899516641461186648491413414363573806569668739058608382290001361) (((613689422607421875 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G034082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P05AtanPositive_exact : atanP q11EdgeS003G034082P05AtanMagnitude = q11EdgeS003G034082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G034082P05AtanMagnitude q11EdgeS003G034082P05AtanReduced q11EdgeS003G034082P05AtanShifted q11EdgeS003G034082P05AtanPositive
    q11EdgeS003G034082P05AtanReduced_exact q11EdgeS003G034082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P05AtanMagnitude = N3.frac (927531349469181685477) (307588761012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (307588761012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307588761012499999999 rfl
  have hInt7 : (1 : Int) * 307588761012500000000 < (927531349469181685477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 619942588456681685476 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G034082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G034082P05AtanShifted.lo = N3.frac (272426723683805427002556271972540703209467103891331809153741266569630112530714289035053299587794497709191709020263823698586187383662698563407872559) (((613689422607421875 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_5ac0b89f937e7e5f
  have hBridge24 : q11EdgeS003G034082P05AtanShifted.hi = N3.frac (272426723684579537648641893009718044036509062638063007150620280691773946817661490299954600839364019880792782893794146646078959089666520125671308753) (((613689422607421875 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_6f2b9939ff8a37bc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 429 : Nat) : Int) - (272426723684579537648641893009718044036509062638063007150620280691773946817661490299954600839364019880792782893794146646078959089666520125671308753 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 429 : Nat) : Int) : Int) = (1063973854432893740355448772784536547332287408221950172459989109449693892817156160635407414123286000966505246971653683001082647583673761509338677807 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082P05AtanShifted.hi) = N3.frac (1063973854432893740355448772784536547332287408221950172459989109449693892817156160635407414123286000966505246971653683001082647583673761509338677807) (((613689422607421875 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 429 : Nat) : Int) - (272426723683805427002556271972540703209467103891331809153741266569630112530714289035053299587794497709191709020263823698586187383662698563407872559 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 429 : Nat) : Int) : Int) = (1063973854433667851005788288980879137893584941975872252098163907706712876750200076897899516641461186648491413414363573806569668739058608382290001361 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082P05AtanShifted.lo) = N3.frac (1063973854433667851005788288980879137893584941975872252098163907706712876750200076897899516641461186648491413414363573806569668739058608382290001361) (((613689422607421875 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G034082P05AtanPositive.lo = N3.frac (1063973854432893740355448772784536547332287408221950172459989109449693892817156160635407414123286000966505246971653683001082647583673761509338677807) (((613689422607421875 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_d36b9ad8633b3a5c
  have hBridge46 : q11EdgeS003G034082P05AtanPositive.hi = N3.frac (1063973854433667851005788288980879137893584941975872252098163907706712876750200076897899516641461186648491413414363573806569668739058608382290001361) (((613689422607421875 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_33ba21e0a6548957
  have hInt47 : (((613689422607421875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (1063973854432893740355448772784536547332287408221950172459989109449693892817156160635407414123286000966505246971653683001082647583673761509338677807 : Int) * ((613689422607421875 * 2 ^ 429 : Nat) : Int) = (1063973854432893740355448772784536547332287408221950172459989109449693892817156160635407414123286000966505246971653683001082647583673761509338677807 : Int) * ((613689422607421875 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082P05AtanShifted.hi) = q11EdgeS003G034082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (1063973854433667851005788288980879137893584941975872252098163907706712876750200076897899516641461186648491413414363573806569668739058608382290001361 : Int) * ((613689422607421875 * 2 ^ 429 : Nat) : Int) = (1063973854433667851005788288980879137893584941975872252098163907706712876750200076897899516641461186648491413414363573806569668739058608382290001361 : Int) * ((613689422607421875 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082P05AtanShifted.lo) = q11EdgeS003G034082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G034082P05AtanValue_exact : atanI q11EdgeS003G034082P05AtanArgument = q11EdgeS003G034082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G034082P05AtanArgument q11EdgeS003G034082P05AtanMagnitude q11EdgeS003G034082P05AtanPositive q11EdgeS003G034082P05AtanValue
    q11EdgeS003G034082P05AtanMagnitude_exact q11EdgeS003G034082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P05AtanArgument = N3.frac (927531349469181685477) (307588761012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (307588761012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307588761012499999999 rfl
  have hInt7 : (0 : Int) * 307588761012500000000 ≤ (927531349469181685477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 927531349469181685477 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G034082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082P05AtanPositive.lo = N3.frac (1063973854432893740355448772784536547332287408221950172459989109449693892817156160635407414123286000966505246971653683001082647583673761509338677807) (((613689422607421875 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_d36b9ad8633b3a5c
  have hBridge10 : q11EdgeS003G034082P05AtanPositive.hi = N3.frac (1063973854433667851005788288980879137893584941975872252098163907706712876750200076897899516641461186648491413414363573806569668739058608382290001361) (((613689422607421875 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_33ba21e0a6548957
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1375035797577 : Int) * ((613689422607421875 * 2 ^ 429 : Nat) : Int) ≤ (1063973854432893740355448772784536547332287408221950172459989109449693892817156160635407414123286000966505246971653683001082647583673761509338677807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 270163839360205321015057694895127042449773027081393643880545055193376409893063709072495238812439930021590116717198900885505335273784260850175967232 rfl
  have hInt13 : (1063973854432893740355448772784536547332287408221950172459989109449693892817156160635407414123286000966505246971653683001082647583673761509338677807 : Int) * 1099511627776 < ((1375035797577 : Int)+1) * ((613689422607421875 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 580615192472844625836057306543049285809383799893636285338797944324783843428068993004523275023473641577259773159006161252072136726215739149824032767 rfl
  have hBridge14 : (rdn q11EdgeS003G034082P05AtanPositive.lo) = N3.frac (1375035797577) 1099511627776 := root129_rdn_cert (1375035797577 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1375035797579 : Int)-1) * ((613689422607421875 * 2 ^ 429 : Nat) : Int) < (1063973854433667851005788288980879137893584941975872252098163907706712876750200076897899516641461186648491413414363573806569668739058608382290001361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 270528468760694794260900459265895558619785807343041255856552697229923120838460741098943759308184904560759714917244261746469076276997486922365403135 rfl
  have hInt17 : (1063973854433667851005788288980879137893584941975872252098163907706712876750200076897899516641461186648491413414363573806569668739058608382290001361 : Int) * 1099511627776 ≤ (1375035797579 : Int) * ((613689422607421875 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 580250563072355152590214542172280769639371019631988673362790302288237132482671960978074754527728667038090174958960800391108395723002513077634596864 rfl
  have hBridge18 : (rup q11EdgeS003G034082P05AtanPositive.hi) = N3.frac (1375035797579) 1099511627776 := root129_rup_cert (1375035797579 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G034082P05AtanValue.lo = N3.frac (1375035797577) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G034082P05AtanValue.hi = N3.frac (1375035797579) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1375035797577 : Int) * 1099511627776 = (1375035797577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G034082P05AtanPositive.lo) = q11EdgeS003G034082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1375035797579 : Int) * 1099511627776 = (1375035797579 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G034082P05AtanPositive.hi) = q11EdgeS003G034082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G034082P05 : EV := ⟨⟨((-286184569837 : Rat) / 1099511627776), ((-143092284917 : Rat) / 549755813888)⟩, ⟨((110443577831 : Rat) / 274877906944), ((441774311325 : Rat) / 1099511627776)⟩, ⟨((1375035797577 : Rat) / 1099511627776), ((1375035797579 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G034082P05AtU_exact : edge q11EdgeS003G034082P05U q11EdgeS003G034082Y = q11EdgeS003G034082P05 := by
  refine q11Edge082_exact q11EdgeS003G034082P05U q11EdgeS003G034082Y q11EdgeS003G034082P05LogArgument q11EdgeS003G034082P05AtanArgument q11EdgeS003G034082P05LogValue q11EdgeS003G034082P05AtanValue q11EdgeS003G034082P05
    q11EdgeS003G034082P05LogArgument_exact q11EdgeS003G034082P05AtanArgument_exact q11EdgeS003G034082P05LogValue_exact q11EdgeS003G034082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P05U = N3.frac (927531349469181685477) (653866221742897302500) := rfl
  have hBridge5 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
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
  have hInt17 : 0 < (653866221742897302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 653866221742897302499 rfl
  have hInt18 : (0 : Int) * 653866221742897302500 ≤ (927531349469181685477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 927531349469181685477 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G034082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (261546488697158921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261546488697158920 rfl
  have hInt22 : (0 : Int) * 261546488697158921 ≤ (123035504405000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123035504405000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G034082P05LogValue.lo = N3.frac (110443577831) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G034082P05LogValue.hi = N3.frac (441774311325) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (110443577831 : Int) * (274877906944 : Int) = (110443577831 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P05LogValue.lo) = N3.frac (110443577831) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (441774311325 : Int) * (1099511627776 : Int) = (441774311325 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P05LogValue.hi) = N3.frac (441774311325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G034082P05AtanValue.lo = N3.frac (1375035797577) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G034082P05AtanValue.hi = N3.frac (1375035797579) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((110443577831 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-164434329113 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P05LogValue.lo) - (1 : Rat)) = N3.frac (-164434329113) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (653866221742897302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (179733378454068994209543618560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (927531349469181685477 : Int) * (-164434329113 : Int) * (179733378454068994209543618560000 : Int) = (-152517995181240439120517070391901 : Int) * 653866221742897302500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P05LogValue.lo) - (1 : Rat))) = N3.frac (-152517995181240439120517070391901) (179733378454068994209543618560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (264313791844219109131681792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (123035504405000000 : Int) * (1375035797577 : Int) * (264313791844219109131681792 : Int) = (155494690192847124840703125 : Int) * 261546488697158921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G034082Y * q11EdgeS003G034082P05AtanValue.lo) = N3.frac (155494690192847124840703125) (264313791844219109131681792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (179733378454068994209543618560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (264313791844219109131681792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (179733378454068994209543618560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-152517995181240439120517070391901 : Int) * 264313791844219109131681792 + (155494690192847124840703125 : Int) * 179733378454068994209543618560000) * (179733378454068994209543618560000 : Int) = (-46781605850104394228838945391901 : Int) * 179733378454068994209543618560000 * 264313791844219109131681792 := rfl
  have hBridge57 : ((q11EdgeS003G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P05AtanValue.lo)) = N3.frac (-46781605850104394228838945391901) (179733378454068994209543618560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((441774311325 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-657737316451 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P05LogValue.hi) - (1 : Rat)) = N3.frac (-657737316451) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (653866221742897302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (718933513816275976838174474240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (927531349469181685477 : Int) * (-657737316451 : Int) * (718933513816275976838174474240000 : Int) = (-610071980724034225132599099882127 : Int) * 653866221742897302500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P05LogValue.hi) - (1 : Rat))) = N3.frac (-610071980724034225132599099882127) (718933513816275976838174474240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4493334461351724855238590464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (123035504405000000 : Int) * (1375035797579 : Int) * (4493334461351724855238590464 : Int) = (2643409733282245981804609375 : Int) * 261546488697158921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G034082Y * q11EdgeS003G034082P05AtanValue.hi) = N3.frac (2643409733282245981804609375) (4493334461351724855238590464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (718933513816275976838174474240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4493334461351724855238590464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (718933513816275976838174474240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-610071980724034225132599099882127 : Int) * 4493334461351724855238590464 + (2643409733282245981804609375 : Int) * 718933513816275976838174474240000) * (718933513816275976838174474240000 : Int) = (-187126423398874868043861599882127 : Int) * 718933513816275976838174474240000 * 4493334461351724855238590464 := rfl
  have hBridge77 : ((q11EdgeS003G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P05AtanValue.hi)) = N3.frac (-187126423398874868043861599882127) (718933513816275976838174474240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (179733378454068994209543618560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-286184569837 : Int) * 179733378454068994209543618560000 ≤ (-46781605850104394228838945391901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4932412096355227289766617677824 rfl
  have hInt80 : (-46781605850104394228838945391901 : Int) * 1099511627776 < ((-286184569837 : Int)+1) * 179733378454068994209543618560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174800966357713766919777000882175 rfl
  have hBridge81 : (rdn ((q11EdgeS003G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P05AtanValue.lo))) = N3.frac (-286184569837) 1099511627776 := root129_rdn_cert (-286184569837 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (718933513816275976838174474240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-286184569834 : Int)-1) * 718933513816275976838174474240000 < (-187126423398874868043861599882127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278088963233912665794621051240447 rfl
  have hInt84 : (-187126423398874868043861599882127 : Int) * 1099511627776 ≤ (-286184569834 : Int) * 718933513816275976838174474240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 440844550582363311043553422999552 rfl
  have hBridge85 : (rup ((q11EdgeS003G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P05AtanValue.hi))) = N3.frac (-286184569834) 1099511627776 := root129_rup_cert (-286184569834 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G034082P05.g.lo = N3.frac (-286184569837) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-286184569837 : Int) * 1099511627776 = (-286184569837 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P05AtanValue.lo))) = q11EdgeS003G034082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G034082P05.g.hi = N3.frac (-143092284917) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-286184569834 : Int) * 549755813888 = (-143092284917 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P05AtanValue.hi))) = q11EdgeS003G034082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G034082P05.l.lo = N3.frac (110443577831) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (110443577831 : Int) * 274877906944 = (110443577831 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P05LogValue.lo) = q11EdgeS003G034082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G034082P05.l.hi = N3.frac (441774311325) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (441774311325 : Int) * 1099511627776 = (441774311325 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P05LogValue.hi) = q11EdgeS003G034082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G034082P05.a.lo = N3.frac (1375035797577) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1375035797577 : Int) * 1099511627776 = (1375035797577 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G034082P05AtanValue.lo = q11EdgeS003G034082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G034082P05.a.hi = N3.frac (1375035797579) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1375035797579 : Int) * 1099511627776 = (1375035797579 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G034082P05AtanValue.hi = q11EdgeS003G034082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G034082P05_exact : edge (q11EdgeS003G034082X - pinnedEdge 5) q11EdgeS003G034082Y = q11EdgeS003G034082P05 := by
  rw [q11EdgeS003G034082P05U_exact]
  exact q11EdgeS003G034082P05AtU_exact

end Li2Lean.P0.Q11Data
end
