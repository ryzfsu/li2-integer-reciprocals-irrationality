/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G032.Coordinates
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
def q11EdgeS002G032082P01U : Rat := ((5068675532487852814583 : Rat) / 2518706145301118022500)
def q11EdgeS002G032082P01LogArgument : Rat := ((25936713895075000827706995135008554977463889 : Rat) / 6343880646377616652372668588474310506250000)
def q11EdgeS002G032082P01AtanArgument : Rat := ((5068675532487852814583 : Rat) / 495219387175000000000)
theorem q11EdgeS002G032082P01U_exact : q11EdgeS002G032082X - pinnedEdge 1 = q11EdgeS002G032082P01U := by
  have hBridge1 : q11EdgeS002G032082X = N3.frac (12026380673951544146041) (5037412290602236045000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2518706145301118022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026380673951544146041 : Int) * 32 - (12 : Int) * 5037412290602236045000) * (2518706145301118022500 : Int) = (5068675532487852814583 : Int) * 5037412290602236045000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G032082X - pinnedEdge 1) = N3.frac (5068675532487852814583) (2518706145301118022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G032082P01U = N3.frac (5068675532487852814583) (2518706145301118022500) := rfl
  have hInt9 : (2518706145301118022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2518706145301118022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5068675532487852814583 : Int) * 2518706145301118022500 = (5068675532487852814583 : Int) * 2518706145301118022500 := rfl
  have hBridge12 : (q11EdgeS002G032082X - pinnedEdge 1) = q11EdgeS002G032082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G032082P01LogArgument_exact : q11EdgeS002G032082P01U ^ 2 + q11EdgeS002G032082Y ^ 2 = q11EdgeS002G032082P01LogArgument := by
  have hBridge1 : q11EdgeS002G032082P01U = N3.frac (5068675532487852814583) (2518706145301118022500) := rfl
  have hInt2 : (2518706145301118022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2518706145301118022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6343880646377616652372668588474310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5068675532487852814583 : Int) * (5068675532487852814583 : Int) * (6343880646377616652372668588474310506250000 : Int) = (25691471653641018273226370135008554977463889 : Int) * 2518706145301118022500 * 2518706145301118022500 := rfl
  have hBridge6 : (q11EdgeS002G032082P01U * q11EdgeS002G032082P01U) = N3.frac (25691471653641018273226370135008554977463889) (6343880646377616652372668588474310506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P01U ^ 2) = (q11EdgeS002G032082P01U * q11EdgeS002G032082P01U) := pow_two q11EdgeS002G032082P01U
  have hBridge8 : (q11EdgeS002G032082P01U ^ 2) = N3.frac (25691471653641018273226370135008554977463889) (6343880646377616652372668588474310506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt10 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1015020903420418664379626974155889681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (198087754870000000 : Int) * (198087754870000000 : Int) * (1015020903420418664379626974155889681 : Int) = (39238758629437208716900000000000000 : Int) * 1007482458120447209 * 1007482458120447209 := rfl
  have hBridge14 : (q11EdgeS002G032082Y * q11EdgeS002G032082Y) = N3.frac (39238758629437208716900000000000000) (1015020903420418664379626974155889681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G032082Y ^ 2) = (q11EdgeS002G032082Y * q11EdgeS002G032082Y) := pow_two q11EdgeS002G032082Y
  have hBridge16 : (q11EdgeS002G032082Y ^ 2) = N3.frac (39238758629437208716900000000000000) (1015020903420418664379626974155889681) := hBridge15.trans hBridge14
  have hInt17 : (6343880646377616652372668588474310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1015020903420418664379626974155889681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6343880646377616652372668588474310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25691471653641018273226370135008554977463889 : Int) * 1015020903420418664379626974155889681 + (39238758629437208716900000000000000 : Int) * 6343880646377616652372668588474310506250000) * (6343880646377616652372668588474310506250000 : Int) = (25936713895075000827706995135008554977463889 : Int) * 6343880646377616652372668588474310506250000 * 1015020903420418664379626974155889681 := rfl
  have hBridge21 : ((q11EdgeS002G032082P01U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = N3.frac (25936713895075000827706995135008554977463889) (6343880646377616652372668588474310506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G032082P01LogArgument = N3.frac (25936713895075000827706995135008554977463889) (6343880646377616652372668588474310506250000) := rfl
  have hInt23 : (6343880646377616652372668588474310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6343880646377616652372668588474310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25936713895075000827706995135008554977463889 : Int) * 6343880646377616652372668588474310506250000 = (25936713895075000827706995135008554977463889 : Int) * 6343880646377616652372668588474310506250000 := rfl
  have hBridge26 : ((q11EdgeS002G032082P01U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = q11EdgeS002G032082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G032082P01AtanArgument_exact : q11EdgeS002G032082P01U / q11EdgeS002G032082Y = q11EdgeS002G032082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G032082P01U = N3.frac (5068675532487852814583) (2518706145301118022500) := rfl
  have hBridge2 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt3 : (2518706145301118022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (495219387175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (198087754870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5068675532487852814583 : Int) * 1007482458120447209 * (495219387175000000000 : Int) = (5068675532487852814583 : Int) * 2518706145301118022500 * (198087754870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G032082P01U / q11EdgeS002G032082Y) = N3.frac (5068675532487852814583) (495219387175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G032082P01AtanArgument = N3.frac (5068675532487852814583) (495219387175000000000) := rfl
  have hInt10 : (495219387175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (495219387175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5068675532487852814583 : Int) * 495219387175000000000 = (5068675532487852814583 : Int) * 495219387175000000000 := rfl
  have hBridge13 : (q11EdgeS002G032082P01U / q11EdgeS002G032082Y) = q11EdgeS002G032082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G032082P01LogK : Int := 2
def q11EdgeS002G032082P01LogDown : Rat := ((1123827831243 : Rat) / 1099511627776)
def q11EdgeS002G032082P01LogUp : Rat := ((280956957811 : Rat) / 274877906944)
def q11EdgeS002G032082P01LogY : Rat := ((24316203467 : Rat) / 2223339459019)
theorem q11EdgeS002G032082P01LogK_exact : logRed q11EdgeS002G032082P01LogArgument = q11EdgeS002G032082P01LogK := by
  have hBridge1 : q11EdgeS002G032082P01LogArgument = N3.frac (25936713895075000827706995135008554977463889) (6343880646377616652372668588474310506250000) := rfl
  have hInt2 : (6343880646377616652372668588474310506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1293381422814177029097953778960825180824991 : Int) * 25936713895075000827706995135008554977463889 + (5287940582534649030678550729341498749003749 : Int) * 6343880646377616652372668588474310506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G032082P01LogArgument.num = (25936713895075000827706995135008554977463889 : Int) ∧ q11EdgeS002G032082P01LogArgument.den = (6343880646377616652372668588474310506250000 : Nat) := N3.canonical hInt2 (-1293381422814177029097953778960825180824991) (5287940582534649030678550729341498749003749) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25936713895075000827706995135008554977463889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25936713895075000827706995135008554977463889 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25936713895075000827706995135008554977463889 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6343880646377616652372668588474310506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6343880646377616652372668588474310506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6343880646377616652372668588474310506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6343880646377616652372668588474310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25936713895075000827706995135008554977463889 : Int) * 1 * (25375522585510466609490674353897242025000000 : Int) = (25936713895075000827706995135008554977463889 : Int) * 6343880646377616652372668588474310506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G032082P01LogArgument / pow2z (2 : Int)) = N3.frac (25936713895075000827706995135008554977463889) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25375522585510466609490674353897242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25375522585510466609490674353897242024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25936713895075000827706995135008554977463889 : Int) * 3 ≤ (4 : Int) * 25375522585510466609490674353897242025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23691948656816863954841712010563303167608333 rfl
  have hBridge42 : (q11EdgeS002G032082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25375522585510466609490674353897242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25375522585510466609490674353897242024999999 rfl
  have hInt45 : (2 : Int) * 25375522585510466609490674353897242025000000 ≤ (25936713895075000827706995135008554977463889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27059096514204069264139636697231180882391667 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G032082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G032082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G032082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25936713895075000827706995135008554977463889 : Int) - (Nat.log2 6343880646377616652372668588474310506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G032082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G032082P01LogDown_exact : rdn (q11EdgeS002G032082P01LogArgument / pow2z q11EdgeS002G032082P01LogK) = q11EdgeS002G032082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G032082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G032082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P01LogArgument = N3.frac (25936713895075000827706995135008554977463889) (6343880646377616652372668588474310506250000) := rfl
  have hInt10 : (6343880646377616652372668588474310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25936713895075000827706995135008554977463889 : Int) * 1 * (25375522585510466609490674353897242025000000 : Int) = (25936713895075000827706995135008554977463889 : Int) * 6343880646377616652372668588474310506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P01LogArgument / pow2z q11EdgeS002G032082P01LogK) = N3.frac (25936713895075000827706995135008554977463889) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25375522585510466609490674353897242025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1123827831243 : Int) * 25375522585510466609490674353897242025000000 ≤ (25936713895075000827706995135008554977463889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2319723855793582501071397122080003574380864 rfl
  have hInt18 : (25936713895075000827706995135008554977463889 : Int) * 1099511627776 < ((1123827831243 : Int)+1) * 25375522585510466609490674353897242025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23055798729716884108419277231817238450619135 rfl
  have hBridge19 : (rdn (q11EdgeS002G032082P01LogArgument / pow2z q11EdgeS002G032082P01LogK)) = N3.frac (1123827831243) 1099511627776 := root129_rdn_cert (1123827831243 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082P01LogDown = N3.frac (1123827831243) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1123827831243 : Int) * 1099511627776 = (1123827831243 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G032082P01LogArgument / pow2z q11EdgeS002G032082P01LogK)) = q11EdgeS002G032082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082P01LogUp_exact : rup (q11EdgeS002G032082P01LogArgument / pow2z q11EdgeS002G032082P01LogK) = q11EdgeS002G032082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G032082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G032082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P01LogArgument = N3.frac (25936713895075000827706995135008554977463889) (6343880646377616652372668588474310506250000) := rfl
  have hInt10 : (6343880646377616652372668588474310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25936713895075000827706995135008554977463889 : Int) * 1 * (25375522585510466609490674353897242025000000 : Int) = (25936713895075000827706995135008554977463889 : Int) * 6343880646377616652372668588474310506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P01LogArgument / pow2z q11EdgeS002G032082P01LogK) = N3.frac (25936713895075000827706995135008554977463889) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25375522585510466609490674353897242025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1123827831244 : Int)-1) * 25375522585510466609490674353897242025000000 < (25936713895075000827706995135008554977463889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2319723855793582501071397122080003574380863 rfl
  have hInt18 : (25936713895075000827706995135008554977463889 : Int) * 1099511627776 ≤ (1123827831244 : Int) * 25375522585510466609490674353897242025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23055798729716884108419277231817238450619136 rfl
  have hBridge19 : (rup (q11EdgeS002G032082P01LogArgument / pow2z q11EdgeS002G032082P01LogK)) = N3.frac (1123827831244) 1099511627776 := root129_rup_cert (1123827831244 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082P01LogUp = N3.frac (280956957811) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1123827831244 : Int) * 274877906944 = (280956957811 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G032082P01LogArgument / pow2z q11EdgeS002G032082P01LogK)) = q11EdgeS002G032082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082P01LogY_exact : logCoordinate q11EdgeS002G032082P01LogDown = q11EdgeS002G032082P01LogY := by
  have hBridge1 : q11EdgeS002G032082P01LogDown = N3.frac (1123827831243) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1123827831243 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (24316203467 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G032082P01LogDown - (1 : Rat)) = N3.frac (24316203467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1123827831243 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2223339459019 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G032082P01LogDown + (1 : Rat)) = N3.frac (2223339459019) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24316203467 : Int) * 1099511627776 * (2223339459019 : Int) = (24316203467 : Int) * 1099511627776 * (2223339459019 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G032082P01LogDown - (1 : Rat)) / (q11EdgeS002G032082P01LogDown + (1 : Rat))) = N3.frac (24316203467) (2223339459019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G032082P01LogDown = ((q11EdgeS002G032082P01LogDown - (1 : Rat)) / (q11EdgeS002G032082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G032082P01LogDown = N3.frac (24316203467) (2223339459019) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G032082P01LogY = N3.frac (24316203467) (2223339459019) := rfl
  have hInt23 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24316203467 : Int) * 2223339459019 = (24316203467 : Int) * 2223339459019 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G032082P01LogDown = q11EdgeS002G032082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G032082P01LogH0 : Rat := ((1461101118455397799832529746695215391170172308621962360158242817649503468802606672929584562392080544419613064926290037719658004 : Rat) / 1461042860819397419499774744228068576438502894193444554419541594674881037257549814425347134631564742460175198683975282799561495)
def q11EdgeS002G032082P01LogH1 : Rat := ((98528375026912669292049050748496774742953111378381302554743738782207524111040992713157860641408063781 : Rat) / 295563911218293695801503529236197711657609583282547898699961334133264788860480230068664294057159665295)
def q11EdgeS002G032082P01LogH2 : Rat := ((11959332934306230080905789595131026825059780204355451277861731674854632502944 : Rat) / 59791555714979060602229432084164103257433980304557565982987747353324322481095)
def q11EdgeS002G032082P01LogH3 : Rat := ((345621430404227493189779112615884297664813955028105 : Rat) / 2419124933136404837726329117852461179902831882177779)
def q11EdgeS002G032082P01LogH4 : Rat := ((54380943350099332270246772 : Rat) / 489380596653059058463793739)
def q11EdgeS002G032082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082P01LogP1 : Rat := ((591277751048542820089 : Rat) / 4943238350030899580442361)
def q11EdgeS002G032082P01LogP2 : Rat := ((349609378885022579981199485060193021967921 : Rat) / 24435605385216210482084132503560213938412443254321)
def q11EdgeS002G032082P01LogP3 : Rat := ((206716247292614063856143940325479009260782316226673013832364969 : Rat) / 120791021646422344650968549664977986378654505665772860571692418895604691881)
def q11EdgeS002G032082P01LogP4 : Rat := ((122226717804371272189629774408207389465930820088370146691176743335000620095553062241 : Rat) / 597098810542007466265663695426662043752746632894036158989820877036898563354505515290230897085171041)
def q11EdgeS002G032082P01LogP5 : Rat := ((72269938821413533361739706298383468415611934175282155185569055454691737529115884701023370280317882159449 : Rat) / 2951601739029085695959140897430441568562632109481706170544528474090668762136464271566357847740534833252879189260556126867801)
def q11EdgeS002G032082P01LogP6 : Rat := ((42731606894741171285143836838157442059252686586751736508068291014429670032520702430227087568060441946023928570594635618370961 : Rat) / 14590470910386471433070607169899365747594562670742722664255786776727646526595688827607993655738327508505739755476923918771847869295480635260947318161)
theorem q11EdgeS002G032082P01LogH6_exact : hsum (q11EdgeS002G032082P01LogY ^ 2) 6 0 = q11EdgeS002G032082P01LogH6 := by
  have hBridge1 : q11EdgeS002G032082P01LogY = N3.frac (24316203467) (2223339459019) := rfl
  have hInt2 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24316203467 : Int) * (24316203467 : Int) * (4943238350030899580442361 : Int) = (591277751048542820089 : Int) * 2223339459019 * 2223339459019 := rfl
  have hBridge6 : (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) = N3.frac (591277751048542820089) (4943238350030899580442361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P01LogY ^ 2) = (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) := pow_two q11EdgeS002G032082P01LogY
  have hBridge8 : (q11EdgeS002G032082P01LogY ^ 2) = N3.frac (591277751048542820089) (4943238350030899580442361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G032082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G032082P01LogH5_exact : hsum (q11EdgeS002G032082P01LogY ^ 2) 5 1 = q11EdgeS002G032082P01LogH5 := by
  have hBridge1 : q11EdgeS002G032082P01LogY = N3.frac (24316203467) (2223339459019) := rfl
  have hInt2 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24316203467 : Int) * (24316203467 : Int) * (4943238350030899580442361 : Int) = (591277751048542820089 : Int) * 2223339459019 * 2223339459019 := rfl
  have hBridge6 : (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) = N3.frac (591277751048542820089) (4943238350030899580442361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P01LogY ^ 2) = (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) := pow_two q11EdgeS002G032082P01LogY
  have hBridge8 : (q11EdgeS002G032082P01LogY ^ 2) = N3.frac (591277751048542820089) (4943238350030899580442361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (591277751048542820089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4943238350030899580442361 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G032082P01LogY ^ 2) * q11EdgeS002G032082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082P01LogY ^ 2) * q11EdgeS002G032082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082P01LogY ^ 2) * q11EdgeS002G032082P01LogH6)) = q11EdgeS002G032082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P01LogY ^ 2) 5 0 q11EdgeS002G032082P01LogH6 q11EdgeS002G032082P01LogH5 q11EdgeS002G032082P01LogH6_exact hBridge32
theorem q11EdgeS002G032082P01LogH4_exact : hsum (q11EdgeS002G032082P01LogY ^ 2) 4 2 = q11EdgeS002G032082P01LogH4 := by
  have hBridge1 : q11EdgeS002G032082P01LogY = N3.frac (24316203467) (2223339459019) := rfl
  have hInt2 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24316203467 : Int) * (24316203467 : Int) * (4943238350030899580442361 : Int) = (591277751048542820089 : Int) * 2223339459019 * 2223339459019 := rfl
  have hBridge6 : (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) = N3.frac (591277751048542820089) (4943238350030899580442361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P01LogY ^ 2) = (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) := pow_two q11EdgeS002G032082P01LogY
  have hBridge8 : (q11EdgeS002G032082P01LogY ^ 2) = N3.frac (591277751048542820089) (4943238350030899580442361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P01LogH4 = N3.frac (54380943350099332270246772) (489380596653059058463793739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54375621850339895384865971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (591277751048542820089 : Int) * (1 : Int) * (54375621850339895384865971 : Int) = (591277751048542820089 : Int) * 4943238350030899580442361 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G032082P01LogY ^ 2) * q11EdgeS002G032082P01LogH5) = N3.frac (591277751048542820089) (54375621850339895384865971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54375621850339895384865971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (489380596653059058463793739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54375621850339895384865971 + (591277751048542820089 : Int) * 9) * (489380596653059058463793739 : Int) = (54380943350099332270246772 : Int) * 9 * 54375621850339895384865971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082P01LogY ^ 2) * q11EdgeS002G032082P01LogH5)) = N3.frac (54380943350099332270246772) (489380596653059058463793739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (489380596653059058463793739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (489380596653059058463793739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54380943350099332270246772 : Int) * 489380596653059058463793739 = (54380943350099332270246772 : Int) * 489380596653059058463793739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082P01LogY ^ 2) * q11EdgeS002G032082P01LogH5)) = q11EdgeS002G032082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P01LogY ^ 2) 4 1 q11EdgeS002G032082P01LogH5 q11EdgeS002G032082P01LogH4 q11EdgeS002G032082P01LogH5_exact hBridge32
theorem q11EdgeS002G032082P01LogH3_exact : hsum (q11EdgeS002G032082P01LogY ^ 2) 3 3 = q11EdgeS002G032082P01LogH3 := by
  have hBridge1 : q11EdgeS002G032082P01LogY = N3.frac (24316203467) (2223339459019) := rfl
  have hInt2 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24316203467 : Int) * (24316203467 : Int) * (4943238350030899580442361 : Int) = (591277751048542820089 : Int) * 2223339459019 * 2223339459019 := rfl
  have hBridge6 : (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) = N3.frac (591277751048542820089) (4943238350030899580442361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P01LogY ^ 2) = (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) := pow_two q11EdgeS002G032082P01LogY
  have hBridge8 : (q11EdgeS002G032082P01LogY ^ 2) = N3.frac (591277751048542820089) (4943238350030899580442361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P01LogH3 = N3.frac (345621430404227493189779112615884297664813955028105) (2419124933136404837726329117852461179902831882177779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P01LogH4 = N3.frac (54380943350099332270246772) (489380596653059058463793739) := rfl
  have hInt19 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (489380596653059058463793739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2419124933136404837726329117852461179902831882177779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (591277751048542820089 : Int) * (54380943350099332270246772 : Int) * (2419124933136404837726329117852461179902831882177779 : Int) = (32154241883944943160667208389843392980829002708 : Int) * 4943238350030899580442361 * 489380596653059058463793739 := rfl
  have hBridge23 : ((q11EdgeS002G032082P01LogY ^ 2) * q11EdgeS002G032082P01LogH4) = N3.frac (32154241883944943160667208389843392980829002708) (2419124933136404837726329117852461179902831882177779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2419124933136404837726329117852461179902831882177779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2419124933136404837726329117852461179902831882177779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2419124933136404837726329117852461179902831882177779 + (32154241883944943160667208389843392980829002708 : Int) * 7) * (2419124933136404837726329117852461179902831882177779 : Int) = (345621430404227493189779112615884297664813955028105 : Int) * 7 * 2419124933136404837726329117852461179902831882177779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082P01LogY ^ 2) * q11EdgeS002G032082P01LogH4)) = N3.frac (345621430404227493189779112615884297664813955028105) (2419124933136404837726329117852461179902831882177779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2419124933136404837726329117852461179902831882177779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2419124933136404837726329117852461179902831882177779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345621430404227493189779112615884297664813955028105 : Int) * 2419124933136404837726329117852461179902831882177779 = (345621430404227493189779112615884297664813955028105 : Int) * 2419124933136404837726329117852461179902831882177779 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082P01LogY ^ 2) * q11EdgeS002G032082P01LogH4)) = q11EdgeS002G032082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P01LogY ^ 2) 3 2 q11EdgeS002G032082P01LogH4 q11EdgeS002G032082P01LogH3 q11EdgeS002G032082P01LogH4_exact hBridge32
theorem q11EdgeS002G032082P01LogH2_exact : hsum (q11EdgeS002G032082P01LogY ^ 2) 2 4 = q11EdgeS002G032082P01LogH2 := by
  have hBridge1 : q11EdgeS002G032082P01LogY = N3.frac (24316203467) (2223339459019) := rfl
  have hInt2 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24316203467 : Int) * (24316203467 : Int) * (4943238350030899580442361 : Int) = (591277751048542820089 : Int) * 2223339459019 * 2223339459019 := rfl
  have hBridge6 : (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) = N3.frac (591277751048542820089) (4943238350030899580442361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P01LogY ^ 2) = (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) := pow_two q11EdgeS002G032082P01LogY
  have hBridge8 : (q11EdgeS002G032082P01LogY ^ 2) = N3.frac (591277751048542820089) (4943238350030899580442361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P01LogH2 = N3.frac (11959332934306230080905789595131026825059780204355451277861731674854632502944) (59791555714979060602229432084164103257433980304557565982987747353324322481095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P01LogH3 = N3.frac (345621430404227493189779112615884297664813955028105) (2419124933136404837726329117852461179902831882177779) := rfl
  have hInt19 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2419124933136404837726329117852461179902831882177779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11958311142995812120445886416832820651486796060911513196597549470664864496219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (591277751048542820089 : Int) * (345621430404227493189779112615884297664813955028105 : Int) * (11958311142995812120445886416832820651486796060911513196597549470664864496219 : Int) = (204358262083592091980635659641234714596828688787616252836440837953601345 : Int) * 4943238350030899580442361 * 2419124933136404837726329117852461179902831882177779 := rfl
  have hBridge23 : ((q11EdgeS002G032082P01LogY ^ 2) * q11EdgeS002G032082P01LogH3) = N3.frac (204358262083592091980635659641234714596828688787616252836440837953601345) (11958311142995812120445886416832820651486796060911513196597549470664864496219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11958311142995812120445886416832820651486796060911513196597549470664864496219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59791555714979060602229432084164103257433980304557565982987747353324322481095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11958311142995812120445886416832820651486796060911513196597549470664864496219 + (204358262083592091980635659641234714596828688787616252836440837953601345 : Int) * 5) * (59791555714979060602229432084164103257433980304557565982987747353324322481095 : Int) = (11959332934306230080905789595131026825059780204355451277861731674854632502944 : Int) * 5 * 11958311142995812120445886416832820651486796060911513196597549470664864496219 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082P01LogY ^ 2) * q11EdgeS002G032082P01LogH3)) = N3.frac (11959332934306230080905789595131026825059780204355451277861731674854632502944) (59791555714979060602229432084164103257433980304557565982987747353324322481095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59791555714979060602229432084164103257433980304557565982987747353324322481095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59791555714979060602229432084164103257433980304557565982987747353324322481095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11959332934306230080905789595131026825059780204355451277861731674854632502944 : Int) * 59791555714979060602229432084164103257433980304557565982987747353324322481095 = (11959332934306230080905789595131026825059780204355451277861731674854632502944 : Int) * 59791555714979060602229432084164103257433980304557565982987747353324322481095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082P01LogY ^ 2) * q11EdgeS002G032082P01LogH3)) = q11EdgeS002G032082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P01LogY ^ 2) 2 3 q11EdgeS002G032082P01LogH3 q11EdgeS002G032082P01LogH2 q11EdgeS002G032082P01LogH3_exact hBridge32
theorem q11EdgeS002G032082P01LogH1_exact : hsum (q11EdgeS002G032082P01LogY ^ 2) 1 5 = q11EdgeS002G032082P01LogH1 := by
  have hBridge1 : q11EdgeS002G032082P01LogY = N3.frac (24316203467) (2223339459019) := rfl
  have hInt2 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24316203467 : Int) * (24316203467 : Int) * (4943238350030899580442361 : Int) = (591277751048542820089 : Int) * 2223339459019 * 2223339459019 := rfl
  have hBridge6 : (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) = N3.frac (591277751048542820089) (4943238350030899580442361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P01LogY ^ 2) = (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) := pow_two q11EdgeS002G032082P01LogY
  have hBridge8 : (q11EdgeS002G032082P01LogY ^ 2) = N3.frac (591277751048542820089) (4943238350030899580442361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P01LogH1 = N3.frac (98528375026912669292049050748496774742953111378381302554743738782207524111040992713157860641408063781) (295563911218293695801503529236197711657609583282547898699961334133264788860480230068664294057159665295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P01LogH2 = N3.frac (11959332934306230080905789595131026825059780204355451277861731674854632502944) (59791555714979060602229432084164103257433980304557565982987747353324322481095) := rfl
  have hInt19 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59791555714979060602229432084164103257433980304557565982987747353324322481095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (295563911218293695801503529236197711657609583282547898699961334133264788860480230068664294057159665295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (591277751048542820089 : Int) * (11959332934306230080905789595131026825059780204355451277861731674854632502944 : Int) * (295563911218293695801503529236197711657609583282547898699961334133264788860480230068664294057159665295 : Int) = (7071287481437358214541003097537523749916950865336321423294071119261157547582690269762622354842016 : Int) * 4943238350030899580442361 * 59791555714979060602229432084164103257433980304557565982987747353324322481095 := rfl
  have hBridge23 : ((q11EdgeS002G032082P01LogY ^ 2) * q11EdgeS002G032082P01LogH2) = N3.frac (7071287481437358214541003097537523749916950865336321423294071119261157547582690269762622354842016) (295563911218293695801503529236197711657609583282547898699961334133264788860480230068664294057159665295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (295563911218293695801503529236197711657609583282547898699961334133264788860480230068664294057159665295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (295563911218293695801503529236197711657609583282547898699961334133264788860480230068664294057159665295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 295563911218293695801503529236197711657609583282547898699961334133264788860480230068664294057159665295 + (7071287481437358214541003097537523749916950865336321423294071119261157547582690269762622354842016 : Int) * 3) * (295563911218293695801503529236197711657609583282547898699961334133264788860480230068664294057159665295 : Int) = (98528375026912669292049050748496774742953111378381302554743738782207524111040992713157860641408063781 : Int) * 3 * 295563911218293695801503529236197711657609583282547898699961334133264788860480230068664294057159665295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082P01LogY ^ 2) * q11EdgeS002G032082P01LogH2)) = N3.frac (98528375026912669292049050748496774742953111378381302554743738782207524111040992713157860641408063781) (295563911218293695801503529236197711657609583282547898699961334133264788860480230068664294057159665295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (295563911218293695801503529236197711657609583282547898699961334133264788860480230068664294057159665295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (295563911218293695801503529236197711657609583282547898699961334133264788860480230068664294057159665295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98528375026912669292049050748496774742953111378381302554743738782207524111040992713157860641408063781 : Int) * 295563911218293695801503529236197711657609583282547898699961334133264788860480230068664294057159665295 = (98528375026912669292049050748496774742953111378381302554743738782207524111040992713157860641408063781 : Int) * 295563911218293695801503529236197711657609583282547898699961334133264788860480230068664294057159665295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082P01LogY ^ 2) * q11EdgeS002G032082P01LogH2)) = q11EdgeS002G032082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P01LogY ^ 2) 1 4 q11EdgeS002G032082P01LogH2 q11EdgeS002G032082P01LogH1 q11EdgeS002G032082P01LogH2_exact hBridge32
theorem q11EdgeS002G032082P01LogH0_exact : hsum (q11EdgeS002G032082P01LogY ^ 2) 0 6 = q11EdgeS002G032082P01LogH0 := by
  have hBridge1 : q11EdgeS002G032082P01LogY = N3.frac (24316203467) (2223339459019) := rfl
  have hInt2 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24316203467 : Int) * (24316203467 : Int) * (4943238350030899580442361 : Int) = (591277751048542820089 : Int) * 2223339459019 * 2223339459019 := rfl
  have hBridge6 : (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) = N3.frac (591277751048542820089) (4943238350030899580442361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P01LogY ^ 2) = (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) := pow_two q11EdgeS002G032082P01LogY
  have hBridge8 : (q11EdgeS002G032082P01LogY ^ 2) = N3.frac (591277751048542820089) (4943238350030899580442361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P01LogH0 = N3.frac (1461101118455397799832529746695215391170172308621962360158242817649503468802606672929584562392080544419613064926290037719658004) (1461042860819397419499774744228068576438502894193444554419541594674881037257549814425347134631564742460175198683975282799561495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P01LogH1 = N3.frac (98528375026912669292049050748496774742953111378381302554743738782207524111040992713157860641408063781) (295563911218293695801503529236197711657609583282547898699961334133264788860480230068664294057159665295) := rfl
  have hInt19 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (295563911218293695801503529236197711657609583282547898699961334133264788860480230068664294057159665295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1461042860819397419499774744228068576438502894193444554419541594674881037257549814425347134631564742460175198683975282799561495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (591277751048542820089 : Int) * (98528375026912669292049050748496774742953111378381302554743738782207524111040992713157860641408063781 : Int) * (1461042860819397419499774744228068576438502894193444554419541594674881037257549814425347134631564742460175198683975282799561495 : Int) = (58257636000380332755002467146814731669414428517805738701222974622431545056858504237427760515801959437866242314754920096509 : Int) * 4943238350030899580442361 * 295563911218293695801503529236197711657609583282547898699961334133264788860480230068664294057159665295 := rfl
  have hBridge23 : ((q11EdgeS002G032082P01LogY ^ 2) * q11EdgeS002G032082P01LogH1) = N3.frac (58257636000380332755002467146814731669414428517805738701222974622431545056858504237427760515801959437866242314754920096509) (1461042860819397419499774744228068576438502894193444554419541594674881037257549814425347134631564742460175198683975282799561495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1461042860819397419499774744228068576438502894193444554419541594674881037257549814425347134631564742460175198683975282799561495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1461042860819397419499774744228068576438502894193444554419541594674881037257549814425347134631564742460175198683975282799561495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1461042860819397419499774744228068576438502894193444554419541594674881037257549814425347134631564742460175198683975282799561495 + (58257636000380332755002467146814731669414428517805738701222974622431545056858504237427760515801959437866242314754920096509 : Int) * 1) * (1461042860819397419499774744228068576438502894193444554419541594674881037257549814425347134631564742460175198683975282799561495 : Int) = (1461101118455397799832529746695215391170172308621962360158242817649503468802606672929584562392080544419613064926290037719658004 : Int) * 1 * 1461042860819397419499774744228068576438502894193444554419541594674881037257549814425347134631564742460175198683975282799561495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082P01LogY ^ 2) * q11EdgeS002G032082P01LogH1)) = N3.frac (1461101118455397799832529746695215391170172308621962360158242817649503468802606672929584562392080544419613064926290037719658004) (1461042860819397419499774744228068576438502894193444554419541594674881037257549814425347134631564742460175198683975282799561495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1461042860819397419499774744228068576438502894193444554419541594674881037257549814425347134631564742460175198683975282799561495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1461042860819397419499774744228068576438502894193444554419541594674881037257549814425347134631564742460175198683975282799561495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1461101118455397799832529746695215391170172308621962360158242817649503468802606672929584562392080544419613064926290037719658004 : Int) * 1461042860819397419499774744228068576438502894193444554419541594674881037257549814425347134631564742460175198683975282799561495 = (1461101118455397799832529746695215391170172308621962360158242817649503468802606672929584562392080544419613064926290037719658004 : Int) * 1461042860819397419499774744228068576438502894193444554419541594674881037257549814425347134631564742460175198683975282799561495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082P01LogY ^ 2) * q11EdgeS002G032082P01LogH1)) = q11EdgeS002G032082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P01LogY ^ 2) 0 5 q11EdgeS002G032082P01LogH1 q11EdgeS002G032082P01LogH0 q11EdgeS002G032082P01LogH1_exact hBridge32
theorem q11EdgeS002G032082P01LogP0_exact : (q11EdgeS002G032082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G032082P01LogP0 := by
  have hBridge1 : q11EdgeS002G032082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G032082P01LogP1_exact : (q11EdgeS002G032082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G032082P01LogP1 := by
  have hBridge1 : q11EdgeS002G032082P01LogP1 = N3.frac (591277751048542820089) (4943238350030899580442361) := rfl
  have hBridge2 : q11EdgeS002G032082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082P01LogY = N3.frac (24316203467) (2223339459019) := rfl
  have hInt4 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24316203467 : Int) * (24316203467 : Int) * (4943238350030899580442361 : Int) = (591277751048542820089 : Int) * 2223339459019 * 2223339459019 := rfl
  have hBridge8 : (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) = N3.frac (591277751048542820089) (4943238350030899580442361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P01LogY ^ 2) = (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) := pow_two q11EdgeS002G032082P01LogY
  have hBridge10 : (q11EdgeS002G032082P01LogY ^ 2) = N3.frac (591277751048542820089) (4943238350030899580442361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (591277751048542820089 : Int) * (4943238350030899580442361 : Int) = (591277751048542820089 : Int) * 1 * 4943238350030899580442361 := rfl
  have hBridge15 : (q11EdgeS002G032082P01LogP0 * (q11EdgeS002G032082P01LogY ^ 2)) = N3.frac (591277751048542820089) (4943238350030899580442361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (591277751048542820089 : Int) * 4943238350030899580442361 = (591277751048542820089 : Int) * 4943238350030899580442361 := rfl
  have hBridge19 : (q11EdgeS002G032082P01LogP0 * (q11EdgeS002G032082P01LogY ^ 2)) = q11EdgeS002G032082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P01LogY ^ 2) 0 q11EdgeS002G032082P01LogP0 q11EdgeS002G032082P01LogP1 q11EdgeS002G032082P01LogP0_exact hBridge19
theorem q11EdgeS002G032082P01LogP2_exact : (q11EdgeS002G032082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G032082P01LogP2 := by
  have hBridge1 : q11EdgeS002G032082P01LogP2 = N3.frac (349609378885022579981199485060193021967921) (24435605385216210482084132503560213938412443254321) := rfl
  have hBridge2 : q11EdgeS002G032082P01LogP1 = N3.frac (591277751048542820089) (4943238350030899580442361) := rfl
  have hBridge3 : q11EdgeS002G032082P01LogY = N3.frac (24316203467) (2223339459019) := rfl
  have hInt4 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24316203467 : Int) * (24316203467 : Int) * (4943238350030899580442361 : Int) = (591277751048542820089 : Int) * 2223339459019 * 2223339459019 := rfl
  have hBridge8 : (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) = N3.frac (591277751048542820089) (4943238350030899580442361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P01LogY ^ 2) = (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) := pow_two q11EdgeS002G032082P01LogY
  have hBridge10 : (q11EdgeS002G032082P01LogY ^ 2) = N3.frac (591277751048542820089) (4943238350030899580442361) := hBridge9.trans hBridge8
  have hInt11 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24435605385216210482084132503560213938412443254321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (591277751048542820089 : Int) * (591277751048542820089 : Int) * (24435605385216210482084132503560213938412443254321 : Int) = (349609378885022579981199485060193021967921 : Int) * 4943238350030899580442361 * 4943238350030899580442361 := rfl
  have hBridge15 : (q11EdgeS002G032082P01LogP1 * (q11EdgeS002G032082P01LogY ^ 2)) = N3.frac (349609378885022579981199485060193021967921) (24435605385216210482084132503560213938412443254321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24435605385216210482084132503560213938412443254321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24435605385216210482084132503560213938412443254321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (349609378885022579981199485060193021967921 : Int) * 24435605385216210482084132503560213938412443254321 = (349609378885022579981199485060193021967921 : Int) * 24435605385216210482084132503560213938412443254321 := rfl
  have hBridge19 : (q11EdgeS002G032082P01LogP1 * (q11EdgeS002G032082P01LogY ^ 2)) = q11EdgeS002G032082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P01LogY ^ 2) 1 q11EdgeS002G032082P01LogP1 q11EdgeS002G032082P01LogP2 q11EdgeS002G032082P01LogP1_exact hBridge19
theorem q11EdgeS002G032082P01LogP3_exact : (q11EdgeS002G032082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G032082P01LogP3 := by
  have hBridge1 : q11EdgeS002G032082P01LogP3 = N3.frac (206716247292614063856143940325479009260782316226673013832364969) (120791021646422344650968549664977986378654505665772860571692418895604691881) := rfl
  have hBridge2 : q11EdgeS002G032082P01LogP2 = N3.frac (349609378885022579981199485060193021967921) (24435605385216210482084132503560213938412443254321) := rfl
  have hBridge3 : q11EdgeS002G032082P01LogY = N3.frac (24316203467) (2223339459019) := rfl
  have hInt4 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24316203467 : Int) * (24316203467 : Int) * (4943238350030899580442361 : Int) = (591277751048542820089 : Int) * 2223339459019 * 2223339459019 := rfl
  have hBridge8 : (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) = N3.frac (591277751048542820089) (4943238350030899580442361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P01LogY ^ 2) = (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) := pow_two q11EdgeS002G032082P01LogY
  have hBridge10 : (q11EdgeS002G032082P01LogY ^ 2) = N3.frac (591277751048542820089) (4943238350030899580442361) := hBridge9.trans hBridge8
  have hInt11 : (24435605385216210482084132503560213938412443254321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (120791021646422344650968549664977986378654505665772860571692418895604691881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (349609378885022579981199485060193021967921 : Int) * (591277751048542820089 : Int) * (120791021646422344650968549664977986378654505665772860571692418895604691881 : Int) = (206716247292614063856143940325479009260782316226673013832364969 : Int) * 24435605385216210482084132503560213938412443254321 * 4943238350030899580442361 := rfl
  have hBridge15 : (q11EdgeS002G032082P01LogP2 * (q11EdgeS002G032082P01LogY ^ 2)) = N3.frac (206716247292614063856143940325479009260782316226673013832364969) (120791021646422344650968549664977986378654505665772860571692418895604691881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (120791021646422344650968549664977986378654505665772860571692418895604691881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (120791021646422344650968549664977986378654505665772860571692418895604691881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (206716247292614063856143940325479009260782316226673013832364969 : Int) * 120791021646422344650968549664977986378654505665772860571692418895604691881 = (206716247292614063856143940325479009260782316226673013832364969 : Int) * 120791021646422344650968549664977986378654505665772860571692418895604691881 := rfl
  have hBridge19 : (q11EdgeS002G032082P01LogP2 * (q11EdgeS002G032082P01LogY ^ 2)) = q11EdgeS002G032082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P01LogY ^ 2) 2 q11EdgeS002G032082P01LogP2 q11EdgeS002G032082P01LogP3 q11EdgeS002G032082P01LogP2_exact hBridge19
theorem q11EdgeS002G032082P01LogP4_exact : (q11EdgeS002G032082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G032082P01LogP4 := by
  have hBridge1 : q11EdgeS002G032082P01LogP4 = N3.frac (122226717804371272189629774408207389465930820088370146691176743335000620095553062241) (597098810542007466265663695426662043752746632894036158989820877036898563354505515290230897085171041) := rfl
  have hBridge2 : q11EdgeS002G032082P01LogP3 = N3.frac (206716247292614063856143940325479009260782316226673013832364969) (120791021646422344650968549664977986378654505665772860571692418895604691881) := rfl
  have hBridge3 : q11EdgeS002G032082P01LogY = N3.frac (24316203467) (2223339459019) := rfl
  have hInt4 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24316203467 : Int) * (24316203467 : Int) * (4943238350030899580442361 : Int) = (591277751048542820089 : Int) * 2223339459019 * 2223339459019 := rfl
  have hBridge8 : (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) = N3.frac (591277751048542820089) (4943238350030899580442361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P01LogY ^ 2) = (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) := pow_two q11EdgeS002G032082P01LogY
  have hBridge10 : (q11EdgeS002G032082P01LogY ^ 2) = N3.frac (591277751048542820089) (4943238350030899580442361) := hBridge9.trans hBridge8
  have hInt11 : (120791021646422344650968549664977986378654505665772860571692418895604691881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (597098810542007466265663695426662043752746632894036158989820877036898563354505515290230897085171041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (206716247292614063856143940325479009260782316226673013832364969 : Int) * (591277751048542820089 : Int) * (597098810542007466265663695426662043752746632894036158989820877036898563354505515290230897085171041 : Int) = (122226717804371272189629774408207389465930820088370146691176743335000620095553062241 : Int) * 120791021646422344650968549664977986378654505665772860571692418895604691881 * 4943238350030899580442361 := rfl
  have hBridge15 : (q11EdgeS002G032082P01LogP3 * (q11EdgeS002G032082P01LogY ^ 2)) = N3.frac (122226717804371272189629774408207389465930820088370146691176743335000620095553062241) (597098810542007466265663695426662043752746632894036158989820877036898563354505515290230897085171041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (597098810542007466265663695426662043752746632894036158989820877036898563354505515290230897085171041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (597098810542007466265663695426662043752746632894036158989820877036898563354505515290230897085171041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122226717804371272189629774408207389465930820088370146691176743335000620095553062241 : Int) * 597098810542007466265663695426662043752746632894036158989820877036898563354505515290230897085171041 = (122226717804371272189629774408207389465930820088370146691176743335000620095553062241 : Int) * 597098810542007466265663695426662043752746632894036158989820877036898563354505515290230897085171041 := rfl
  have hBridge19 : (q11EdgeS002G032082P01LogP3 * (q11EdgeS002G032082P01LogY ^ 2)) = q11EdgeS002G032082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P01LogY ^ 2) 3 q11EdgeS002G032082P01LogP3 q11EdgeS002G032082P01LogP4 q11EdgeS002G032082P01LogP3_exact hBridge19
theorem q11EdgeS002G032082P01LogP5_exact : (q11EdgeS002G032082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G032082P01LogP5 := by
  have hBridge1 : q11EdgeS002G032082P01LogP5 = N3.frac (72269938821413533361739706298383468415611934175282155185569055454691737529115884701023370280317882159449) (2951601739029085695959140897430441568562632109481706170544528474090668762136464271566357847740534833252879189260556126867801) := rfl
  have hBridge2 : q11EdgeS002G032082P01LogP4 = N3.frac (122226717804371272189629774408207389465930820088370146691176743335000620095553062241) (597098810542007466265663695426662043752746632894036158989820877036898563354505515290230897085171041) := rfl
  have hBridge3 : q11EdgeS002G032082P01LogY = N3.frac (24316203467) (2223339459019) := rfl
  have hInt4 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24316203467 : Int) * (24316203467 : Int) * (4943238350030899580442361 : Int) = (591277751048542820089 : Int) * 2223339459019 * 2223339459019 := rfl
  have hBridge8 : (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) = N3.frac (591277751048542820089) (4943238350030899580442361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P01LogY ^ 2) = (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) := pow_two q11EdgeS002G032082P01LogY
  have hBridge10 : (q11EdgeS002G032082P01LogY ^ 2) = N3.frac (591277751048542820089) (4943238350030899580442361) := hBridge9.trans hBridge8
  have hInt11 : (597098810542007466265663695426662043752746632894036158989820877036898563354505515290230897085171041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2951601739029085695959140897430441568562632109481706170544528474090668762136464271566357847740534833252879189260556126867801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122226717804371272189629774408207389465930820088370146691176743335000620095553062241 : Int) * (591277751048542820089 : Int) * (2951601739029085695959140897430441568562632109481706170544528474090668762136464271566357847740534833252879189260556126867801 : Int) = (72269938821413533361739706298383468415611934175282155185569055454691737529115884701023370280317882159449 : Int) * 597098810542007466265663695426662043752746632894036158989820877036898563354505515290230897085171041 * 4943238350030899580442361 := rfl
  have hBridge15 : (q11EdgeS002G032082P01LogP4 * (q11EdgeS002G032082P01LogY ^ 2)) = N3.frac (72269938821413533361739706298383468415611934175282155185569055454691737529115884701023370280317882159449) (2951601739029085695959140897430441568562632109481706170544528474090668762136464271566357847740534833252879189260556126867801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2951601739029085695959140897430441568562632109481706170544528474090668762136464271566357847740534833252879189260556126867801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2951601739029085695959140897430441568562632109481706170544528474090668762136464271566357847740534833252879189260556126867801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72269938821413533361739706298383468415611934175282155185569055454691737529115884701023370280317882159449 : Int) * 2951601739029085695959140897430441568562632109481706170544528474090668762136464271566357847740534833252879189260556126867801 = (72269938821413533361739706298383468415611934175282155185569055454691737529115884701023370280317882159449 : Int) * 2951601739029085695959140897430441568562632109481706170544528474090668762136464271566357847740534833252879189260556126867801 := rfl
  have hBridge19 : (q11EdgeS002G032082P01LogP4 * (q11EdgeS002G032082P01LogY ^ 2)) = q11EdgeS002G032082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P01LogY ^ 2) 4 q11EdgeS002G032082P01LogP4 q11EdgeS002G032082P01LogP5 q11EdgeS002G032082P01LogP4_exact hBridge19
theorem q11EdgeS002G032082P01LogP6_exact : (q11EdgeS002G032082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G032082P01LogP6 := by
  have hBridge1 : q11EdgeS002G032082P01LogP6 = N3.frac (42731606894741171285143836838157442059252686586751736508068291014429670032520702430227087568060441946023928570594635618370961) (14590470910386471433070607169899365747594562670742722664255786776727646526595688827607993655738327508505739755476923918771847869295480635260947318161) := rfl
  have hBridge2 : q11EdgeS002G032082P01LogP5 = N3.frac (72269938821413533361739706298383468415611934175282155185569055454691737529115884701023370280317882159449) (2951601739029085695959140897430441568562632109481706170544528474090668762136464271566357847740534833252879189260556126867801) := rfl
  have hBridge3 : q11EdgeS002G032082P01LogY = N3.frac (24316203467) (2223339459019) := rfl
  have hInt4 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24316203467 : Int) * (24316203467 : Int) * (4943238350030899580442361 : Int) = (591277751048542820089 : Int) * 2223339459019 * 2223339459019 := rfl
  have hBridge8 : (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) = N3.frac (591277751048542820089) (4943238350030899580442361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P01LogY ^ 2) = (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) := pow_two q11EdgeS002G032082P01LogY
  have hBridge10 : (q11EdgeS002G032082P01LogY ^ 2) = N3.frac (591277751048542820089) (4943238350030899580442361) := hBridge9.trans hBridge8
  have hInt11 : (2951601739029085695959140897430441568562632109481706170544528474090668762136464271566357847740534833252879189260556126867801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14590470910386471433070607169899365747594562670742722664255786776727646526595688827607993655738327508505739755476923918771847869295480635260947318161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72269938821413533361739706298383468415611934175282155185569055454691737529115884701023370280317882159449 : Int) * (591277751048542820089 : Int) * (14590470910386471433070607169899365747594562670742722664255786776727646526595688827607993655738327508505739755476923918771847869295480635260947318161 : Int) = (42731606894741171285143836838157442059252686586751736508068291014429670032520702430227087568060441946023928570594635618370961 : Int) * 2951601739029085695959140897430441568562632109481706170544528474090668762136464271566357847740534833252879189260556126867801 * 4943238350030899580442361 := rfl
  have hBridge15 : (q11EdgeS002G032082P01LogP5 * (q11EdgeS002G032082P01LogY ^ 2)) = N3.frac (42731606894741171285143836838157442059252686586751736508068291014429670032520702430227087568060441946023928570594635618370961) (14590470910386471433070607169899365747594562670742722664255786776727646526595688827607993655738327508505739755476923918771847869295480635260947318161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14590470910386471433070607169899365747594562670742722664255786776727646526595688827607993655738327508505739755476923918771847869295480635260947318161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14590470910386471433070607169899365747594562670742722664255786776727646526595688827607993655738327508505739755476923918771847869295480635260947318161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42731606894741171285143836838157442059252686586751736508068291014429670032520702430227087568060441946023928570594635618370961 : Int) * 14590470910386471433070607169899365747594562670742722664255786776727646526595688827607993655738327508505739755476923918771847869295480635260947318161 = (42731606894741171285143836838157442059252686586751736508068291014429670032520702430227087568060441946023928570594635618370961 : Int) * 14590470910386471433070607169899365747594562670742722664255786776727646526595688827607993655738327508505739755476923918771847869295480635260947318161 := rfl
  have hBridge19 : (q11EdgeS002G032082P01LogP5 * (q11EdgeS002G032082P01LogY ^ 2)) = q11EdgeS002G032082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P01LogY ^ 2) 5 q11EdgeS002G032082P01LogP5 q11EdgeS002G032082P01LogP6 q11EdgeS002G032082P01LogP5_exact hBridge19
def q11EdgeS002G032082P01LogPositive : QI := ⟨((774148995367 : Rat) / 549755813888), ((96768624421 : Rat) / 68719476736)⟩
theorem q11EdgeS002G032082P01LogPositive_exact : logPos q11EdgeS002G032082P01LogArgument q11EdgeS002G032082P01LogK = q11EdgeS002G032082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G032082P01LogArgument q11EdgeS002G032082P01LogK q11EdgeS002G032082P01LogDown q11EdgeS002G032082P01LogUp q11EdgeS002G032082P01LogY q11EdgeS002G032082P01LogH0 q11EdgeS002G032082P01LogP6 q11EdgeS002G032082P01LogPositive
    q11EdgeS002G032082P01LogDown_exact q11EdgeS002G032082P01LogUp_exact q11EdgeS002G032082P01LogY_exact q11EdgeS002G032082P01LogH0_exact q11EdgeS002G032082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P01LogDown = N3.frac (1123827831243) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G032082P01LogUp = N3.frac (280956957811) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G032082P01LogY = N3.frac (24316203467) (2223339459019) := rfl
  have hBridge7 : q11EdgeS002G032082P01LogH0 = N3.frac (1461101118455397799832529746695215391170172308621962360158242817649503468802606672929584562392080544419613064926290037719658004) (1461042860819397419499774744228068576438502894193444554419541594674881037257549814425347134631564742460175198683975282799561495) := rfl
  have hBridge8 : q11EdgeS002G032082P01LogP6 = N3.frac (42731606894741171285143836838157442059252686586751736508068291014429670032520702430227087568060441946023928570594635618370961) (14590470910386471433070607169899365747594562670742722664255786776727646526595688827607993655738327508505739755476923918771847869295480635260947318161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1123827831243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123827831242 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G032082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2223339459019 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2223339459018 rfl
  have hInt15 : (0 : Int) * 2223339459019 ≤ (24316203467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24316203467 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G032082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1461042860819397419499774744228068576438502894193444554419541594674881037257549814425347134631564742460175198683975282799561495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3248394243777771169732193781424393081494014474498318811959315114666418576564382387777895140673024914382879985393990446003944590103722873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24316203467 : Int) * (1461101118455397799832529746695215391170172308621962360158242817649503468802606672929584562392080544419613064926290037719658004 : Int) * (3248394243777771169732193781424393081494014474498318811959315114666418576564382387777895140673024914382879985393990446003944590103722873405 : Int) = (35528432082222721665151931845970828287083905077900755134423366671156705038926470718927699182907986747559442712159149914646308730919099868 : Int) * 2223339459019 * 1461042860819397419499774744228068576438502894193444554419541594674881037257549814425347134631564742460175198683975282799561495 := rfl
  have hBridge21 : (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogH0) = N3.frac (35528432082222721665151931845970828287083905077900755134423366671156705038926470718927699182907986747559442712159149914646308730919099868) (3248394243777771169732193781424393081494014474498318811959315114666418576564382387777895140673024914382879985393990446003944590103722873405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3248394243777771169732193781424393081494014474498318811959315114666418576564382387777895140673024914382879985393990446003944590103722873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3248394243777771169732193781424393081494014474498318811959315114666418576564382387777895140673024914382879985393990446003944590103722873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (35528432082222721665151931845970828287083905077900755134423366671156705038926470718927699182907986747559442712159149914646308730919099868 : Int) * (3248394243777771169732193781424393081494014474498318811959315114666418576564382387777895140673024914382879985393990446003944590103722873405 : Int) = (71056864164445443330303863691941656574167810155801510268846733342313410077852941437855398365815973495118885424318299829292617461838199736 : Int) * 1 * 3248394243777771169732193781424393081494014474498318811959315114666418576564382387777895140673024914382879985393990446003944590103722873405 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogH0)) = N3.frac (71056864164445443330303863691941656574167810155801510268846733342313410077852941437855398365815973495118885424318299829292617461838199736) (3248394243777771169732193781424393081494014474498318811959315114666418576564382387777895140673024914382879985393990446003944590103722873405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14590470910386471433070607169899365747594562670742722664255786776727646526595688827607993655738327508505739755476923918771847869295480635260947318161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32439569700731113824219501411153918461928113468915016827277611340409859367542313193711618966349237207784997548998465367900421740606381736262665066257536613944059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24316203467 : Int) * (42731606894741171285143836838157442059252686586751736508068291014429670032520702430227087568060441946023928570594635618370961 : Int) * (32439569700731113824219501411153918461928113468915016827277611340409859367542313193711618966349237207784997548998465367900421740606381736262665066257536613944059 : Int) = (1039070447724386373271455410917686310493051797009836971545760651437839689472445907183163232319783916913459278773253632875033650760321787 : Int) * 2223339459019 * 14590470910386471433070607169899365747594562670742722664255786776727646526595688827607993655738327508505739755476923918771847869295480635260947318161 := rfl
  have hBridge31 : (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogP6) = N3.frac (1039070447724386373271455410917686310493051797009836971545760651437839689472445907183163232319783916913459278773253632875033650760321787) (32439569700731113824219501411153918461928113468915016827277611340409859367542313193711618966349237207784997548998465367900421740606381736262665066257536613944059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2223339459019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (24316203467 : Int) * (24316203467 : Int) * (4943238350030899580442361 : Int) = (591277751048542820089 : Int) * 2223339459019 * 2223339459019 := rfl
  have hBridge36 : (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) = N3.frac (591277751048542820089) (4943238350030899580442361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G032082P01LogY ^ 2) = (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogY) := pow_two q11EdgeS002G032082P01LogY
  have hBridge38 : (q11EdgeS002G032082P01LogY ^ 2) = N3.frac (591277751048542820089) (4943238350030899580442361) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4943238350030899580442361 - (591277751048542820089 : Int) * 1) * (4943238350030899580442361 : Int) = (4942647072279851037622272 : Int) * 1 * 4943238350030899580442361 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G032082P01LogY ^ 2)) = N3.frac (4942647072279851037622272) (4943238350030899580442361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (32439569700731113824219501411153918461928113468915016827277611340409859367542313193711618966349237207784997548998465367900421740606381736262665066257536613944059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4943238350030899580442361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32435689492159437152505590828598430539336580722446423305943505826241935787044586891313312994607285132241466084704604813776338187635942745417138003668753153261568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4942647072279851037622272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1039070447724386373271455410917686310493051797009836971545760651437839689472445907183163232319783916913459278773253632875033650760321787 : Int) * 4943238350030899580442361 * (32435689492159437152505590828598430539336580722446423305943505826241935787044586891313312994607285132241466084704604813776338187635942745417138003668753153261568 : Int) = (1039070447724386373271455410917686310493051797009836971545760651437839689472445907183163232319783916913459278773253632875033650760321787 : Int) * 32439569700731113824219501411153918461928113468915016827277611340409859367542313193711618966349237207784997548998465367900421740606381736262665066257536613944059 * (4942647072279851037622272 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogP6) / ((1 : Rat) - (q11EdgeS002G032082P01LogY ^ 2))) = N3.frac (1039070447724386373271455410917686310493051797009836971545760651437839689472445907183163232319783916913459278773253632875033650760321787) (32435689492159437152505590828598430539336580722446423305943505826241935787044586891313312994607285132241466084704604813776338187635942745417138003668753153261568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (32435689492159437152505590828598430539336580722446423305943505826241935787044586891313312994607285132241466084704604813776338187635942745417138003668753153261568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16217844746079718576252795414299215269668290361223211652971752913120967893522293445656656497303642566120733042352302406888169093817971372708569001834376576630784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1039070447724386373271455410917686310493051797009836971545760651437839689472445907183163232319783916913459278773253632875033650760321787 : Int) * (16217844746079718576252795414299215269668290361223211652971752913120967893522293445656656497303642566120733042352302406888169093817971372708569001834376576630784 : Int) = (1039070447724386373271455410917686310493051797009836971545760651437839689472445907183163232319783916913459278773253632875033650760321787 : Int) * 1 * 32435689492159437152505590828598430539336580722446423305943505826241935787044586891313312994607285132241466084704604813776338187635942745417138003668753153261568 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogP6) / ((1 : Rat) - (q11EdgeS002G032082P01LogY ^ 2)))) = N3.frac (1039070447724386373271455410917686310493051797009836971545760651437839689472445907183163232319783916913459278773253632875033650760321787) (16217844746079718576252795414299215269668290361223211652971752913120967893522293445656656497303642566120733042352302406888169093817971372708569001834376576630784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G032082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G032082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G032082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G032082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((280956957811 : Int) * 1099511627776 - (1123827831243 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G032082P01LogUp - q11EdgeS002G032082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1123827831243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1123827831243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1123827831243 : Int) = (1 : Int) * 1099511627776 * (1123827831243 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G032082P01LogUp - q11EdgeS002G032082P01LogDown) / q11EdgeS002G032082P01LogDown) = N3.frac (1) (1123827831243) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3248394243777771169732193781424393081494014474498318811959315114666418576564382387777895140673024914382879985393990446003944590103722873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16217844746079718576252795414299215269668290361223211652971752913120967893522293445656656497303642566120733042352302406888169093817971372708569001834376576630784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (891981461034384521693903747786456839831755969867276640913446410221653234143726139511116107351700341136640317329376632378849300159988425498971295100890711714693120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((71056864164445443330303863691941656574167810155801510268846733342313410077852941437855398365815973495118885424318299829292617461838199736 : Int) * 16217844746079718576252795414299215269668290361223211652971752913120967893522293445656656497303642566120733042352302406888169093817971372708569001834376576630784 - (1039070447724386373271455410917686310493051797009836971545760651437839689472445907183163232319783916913459278773253632875033650760321787 : Int) * 3248394243777771169732193781424393081494014474498318811959315114666418576564382387777895140673024914382879985393990446003944590103722873405) * (891981461034384521693903747786456839831755969867276640913446410221653234143726139511116107351700341136640317329376632378849300159988425498971295100890711714693120 : Int) = (19511611201543518563715121382820408689442328109192113202104810390335829711497665610057776552319507690453872999359827646901543972241695732572685026901747429975059 : Int) * 3248394243777771169732193781424393081494014474498318811959315114666418576564382387777895140673024914382879985393990446003944590103722873405 * 16217844746079718576252795414299215269668290361223211652971752913120967893522293445656656497303642566120733042352302406888169093817971372708569001834376576630784 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogP6) / ((1 : Rat) - (q11EdgeS002G032082P01LogY ^ 2))))) = N3.frac (19511611201543518563715121382820408689442328109192113202104810390335829711497665610057776552319507690453872999359827646901543972241695732572685026901747429975059) (891981461034384521693903747786456839831755969867276640913446410221653234143726139511116107351700341136640317329376632378849300159988425498971295100890711714693120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G032082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (891981461034384521693903747786456839831755969867276640913446410221653234143726139511116107351700341136640317329376632378849300159988425498971295100890711714693120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (85065981009901477975263952997823413832831952082374252406448975584187816061375249816047297225160631288208038075387633550534181610106318044564370641793318912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((19511611201543518563715121382820408689442328109192113202104810390335829711497665610057776552319507690453872999359827646901543972241695732572685026901747429975059 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 891981461034384521693903747786456839831755969867276640913446410221653234143726139511116107351700341136640317329376632378849300159988425498971295100890711714693120) * (85065981009901477975263952997823413832831952082374252406448975584187816061375249816047297225160631288208038075387633550534181610106318044564370641793318912000000000000000000000 : Int) = (119787262044619771713783633525290010086577986342997062931032096031350361009171267098490348620878397245633621805126757369533867179507180400473979021595234008539103698117596760483 : Int) * 891981461034384521693903747786456839831755969867276640913446410221653234143726139511116107351700341136640317329376632378849300159988425498971295100890711714693120 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogP6) / ((1 : Rat) - (q11EdgeS002G032082P01LogY ^ 2))))) + ((q11EdgeS002G032082P01LogK : Rat) * L2.lo)) = N3.frac (119787262044619771713783633525290010086577986342997062931032096031350361009171267098490348620878397245633621805126757369533867179507180400473979021595234008539103698117596760483) (85065981009901477975263952997823413832831952082374252406448975584187816061375249816047297225160631288208038075387633550534181610106318044564370641793318912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3248394243777771169732193781424393081494014474498318811959315114666418576564382387777895140673024914382879985393990446003944590103722873405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16217844746079718576252795414299215269668290361223211652971752913120967893522293445656656497303642566120733042352302406888169093817971372708569001834376576630784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (891981461034384521693903747786456839831755969867276640913446410221653234143726139511116107351700341136640317329376632378849300159988425498971295100890711714693120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((71056864164445443330303863691941656574167810155801510268846733342313410077852941437855398365815973495118885424318299829292617461838199736 : Int) * 16217844746079718576252795414299215269668290361223211652971752913120967893522293445656656497303642566120733042352302406888169093817971372708569001834376576630784 + (1039070447724386373271455410917686310493051797009836971545760651437839689472445907183163232319783916913459278773253632875033650760321787 : Int) * 3248394243777771169732193781424393081494014474498318811959315114666418576564382387777895140673024914382879985393990446003944590103722873405) * (891981461034384521693903747786456839831755969867276640913446410221653234143726139511116107351700341136640317329376632378849300159988425498971295100890711714693120 : Int) = (19511611201543518563715235680569658371943387969287314147598964626033500793564535643729434714685349659503663147315382823132404452762360790472301280603331065371629 : Int) * 3248394243777771169732193781424393081494014474498318811959315114666418576564382387777895140673024914382879985393990446003944590103722873405 * 16217844746079718576252795414299215269668290361223211652971752913120967893522293445656656497303642566120733042352302406888169093817971372708569001834376576630784 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogP6) / ((1 : Rat) - (q11EdgeS002G032082P01LogY ^ 2))))) = N3.frac (19511611201543518563715235680569658371943387969287314147598964626033500793564535643729434714685349659503663147315382823132404452762360790472301280603331065371629) (891981461034384521693903747786456839831755969867276640913446410221653234143726139511116107351700341136640317329376632378849300159988425498971295100890711714693120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (891981461034384521693903747786456839831755969867276640913446410221653234143726139511116107351700341136640317329376632378849300159988425498971295100890711714693120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1123827831243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (891981461034384521693903747786456839831755969867276640913446410221653234143726139511116107351700341136640317329376632378849300159988425498971295100890711714693120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((19511611201543518563715235680569658371943387969287314147598964626033500793564535643729434714685349659503663147315382823132404452762360790472301280603331065371629 : Int) * 1123827831243 + (1 : Int) * 891981461034384521693903747786456839831755969867276640913446410221653234143726139511116107351700341136640317329376632378849300159988425498971295100890711714693120) * (891981461034384521693903747786456839831755969867276640913446410221653234143726139511116107351700341136640317329376632378849300159988425498971295100890711714693120 : Int) = (19511611202337217950967299178000211253411254455710948920233753905569676130811867639365538929096411689208649397934699135854048350534358423979379822206694516415469 : Int) * 891981461034384521693903747786456839831755969867276640913446410221653234143726139511116107351700341136640317329376632378849300159988425498971295100890711714693120 * 1123827831243 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogP6) / ((1 : Rat) - (q11EdgeS002G032082P01LogY ^ 2))))) + ((q11EdgeS002G032082P01LogUp - q11EdgeS002G032082P01LogDown) / q11EdgeS002G032082P01LogDown)) = N3.frac (19511611202337217950967299178000211253411254455710948920233753905569676130811867639365538929096411689208649397934699135854048350534358423979379822206694516415469) (891981461034384521693903747786456839831755969867276640913446410221653234143726139511116107351700341136640317329376632378849300159988425498971295100890711714693120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G032082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (891981461034384521693903747786456839831755969867276640913446410221653234143726139511116107351700341136640317329376632378849300159988425498971295100890711714693120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (85065981009901477975263952997823413832831952082374252406448975584187816061375249816047297225160631288208038075387633550534181610106318044564370641793318912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((19511611202337217950967299178000211253411254455710948920233753905569676130811867639365538929096411689208649397934699135854048350534358423979379822206694516415469 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 891981461034384521693903747786456839831755969867276640913446410221653234143726139511116107351700341136640317329376632378849300159988425498971295100890711714693120) * (85065981009901477975263952997823413832831952082374252406448975584187816061375249816047297225160631288208038075387633550534181610106318044564370641793318912000000000000000000000 : Int) = (119787262044695464786010743502749781396178504936031020354985386537233425250689392141381952934258100412383290747890874817503855526842177191947786680327164163095221002938781054557 : Int) * 891981461034384521693903747786456839831755969867276640913446410221653234143726139511116107351700341136640317329376632378849300159988425498971295100890711714693120 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogP6) / ((1 : Rat) - (q11EdgeS002G032082P01LogY ^ 2))))) + ((q11EdgeS002G032082P01LogUp - q11EdgeS002G032082P01LogDown) / q11EdgeS002G032082P01LogDown)) + ((q11EdgeS002G032082P01LogK : Rat) * L2.hi)) = N3.frac (119787262044695464786010743502749781396178504936031020354985386537233425250689392141381952934258100412383290747890874817503855526842177191947786680327164163095221002938781054557) (85065981009901477975263952997823413832831952082374252406448975584187816061375249816047297225160631288208038075387633550534181610106318044564370641793318912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (85065981009901477975263952997823413832831952082374252406448975584187816061375249816047297225160631288208038075387633550534181610106318044564370641793318912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1548297990734 : Int) * 85065981009901477975263952997823413832831952082374252406448975584187816061375249816047297225160631288208038075387633550534181610106318044564370641793318912000000000000000000000 ≤ (119787262044619771713783633525290010086577986342997062931032096031350361009171267098490348620878397245633621805126757369533867179507180400473979021595234008539103698117596760483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63088631617631093431256740050527283341975864565896330240565491448269037246262320740224240569058999958447012905626413585456695087445300951997882977580429457340121187847721975808 rfl
  have hInt114 : (119787262044619771713783633525290010086577986342997062931032096031350361009171267098490348620878397245633621805126757369533867179507180400473979021595234008539103698117596760483 : Int) * 1099511627776 < ((1548297990734 : Int)+1) * 85065981009901477975263952997823413832831952082374252406448975584187816061375249816047297225160631288208038075387633550534181610106318044564370641793318912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21977349392270384544007212947296130490856087516477922165883484135918778815112929075823056656101631329761025169761219965077486522661017092566487664212889454659878812152278024191 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogP6) / ((1 : Rat) - (q11EdgeS002G032082P01LogY ^ 2))))) + ((q11EdgeS002G032082P01LogK : Rat) * L2.lo))) = N3.frac (1548297990734) 1099511627776 := root129_rdn_cert (1548297990734 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (85065981009901477975263952997823413832831952082374252406448975584187816061375249816047297225160631288208038075387633550534181610106318044564370641793318912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1548297990736 : Int)-1) * 85065981009901477975263952997823413832831952082374252406448975584187816061375249816047297225160631288208038075387633550534181610106318044564370641793318912000000000000000000000 < (119787262044695464786010743502749781396178504936031020354985386537233425250689392141381952934258100412383290747890874817503855526842177191947786680327164163095221002938781054557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61248063663525644328956609228273324029663734137484254949010984366453688502144747452397188176528827037926726851763654608976907242442479828513536598122911107682436973236932575231 rfl
  have hInt118 : (119787262044695464786010743502749781396178504936031020354985386537233425250689392141381952934258100412383290747890874817503855526842177191947786680327164163095221002938781054557 : Int) * 1099511627776 ≤ (1548297990736 : Int) * 85065981009901477975263952997823413832831952082374252406448975584187816061375249816047297225160631288208038075387633550534181610106318044564370641793318912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23817917346375833646307343769550089803168217944889997457437991217734127559230502363650109048631804250281311223623978941557274367663838216050834043670407804317563026763067424768 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogP6) / ((1 : Rat) - (q11EdgeS002G032082P01LogY ^ 2))))) + ((q11EdgeS002G032082P01LogUp - q11EdgeS002G032082P01LogDown) / q11EdgeS002G032082P01LogDown)) + ((q11EdgeS002G032082P01LogK : Rat) * L2.hi))) = N3.frac (1548297990736) 1099511627776 := root129_rup_cert (1548297990736 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G032082P01LogPositive.lo = N3.frac (774148995367) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G032082P01LogPositive.hi = N3.frac (96768624421) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1548297990734 : Int) * 549755813888 = (774148995367 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogP6) / ((1 : Rat) - (q11EdgeS002G032082P01LogY ^ 2))))) + ((q11EdgeS002G032082P01LogK : Rat) * L2.lo))) = q11EdgeS002G032082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1548297990736 : Int) * 68719476736 = (96768624421 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082P01LogY * q11EdgeS002G032082P01LogP6) / ((1 : Rat) - (q11EdgeS002G032082P01LogY ^ 2))))) + ((q11EdgeS002G032082P01LogUp - q11EdgeS002G032082P01LogDown) / q11EdgeS002G032082P01LogDown)) + ((q11EdgeS002G032082P01LogK : Rat) * L2.hi))) = q11EdgeS002G032082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G032082P01LogValue : QI := ⟨((774148995367 : Rat) / 549755813888), ((96768624421 : Rat) / 68719476736)⟩
theorem q11EdgeS002G032082P01LogValue_exact : logI q11EdgeS002G032082P01LogArgument = q11EdgeS002G032082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G032082P01LogArgument q11EdgeS002G032082P01LogK q11EdgeS002G032082P01LogPositive q11EdgeS002G032082P01LogValue q11EdgeS002G032082P01LogK_exact q11EdgeS002G032082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P01LogArgument = N3.frac (25936713895075000827706995135008554977463889) (6343880646377616652372668588474310506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6343880646377616652372668588474310506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6343880646377616652372668588474310506249999 rfl
  have hInt7 : (0 : Int) * 6343880646377616652372668588474310506250000 < (25936713895075000827706995135008554977463889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25936713895075000827706995135008554977463888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G032082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082P01LogPositive.lo = N3.frac (774148995367) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G032082P01LogPositive.hi = N3.frac (96768624421) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G032082P01LogValue.lo = N3.frac (774148995367) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G032082P01LogValue.hi = N3.frac (96768624421) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (774148995367 : Int) * 549755813888 = (774148995367 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G032082P01LogPositive.lo = q11EdgeS002G032082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96768624421 : Int) * 68719476736 = (96768624421 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G032082P01LogPositive.hi = q11EdgeS002G032082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G032082P01AtanMagnitude : Rat := ((5068675532487852814583 : Rat) / 495219387175000000000)
def q11EdgeS002G032082P01AtanReduced : Rat := ((495219387175000000000 : Rat) / 5068675532487852814583)
def q11EdgeS002G032082P01AtanRatio : Rat := ((495219387175000000000 : Rat) / 5068675532487852814583)
def q11EdgeS002G032082P01AtanDown : Rat := ((107424409199 : Rat) / 1099511627776)
def q11EdgeS002G032082P01AtanUp : Rat := ((6714025575 : Rat) / 68719476736)
def q11EdgeS002G032082P01AtanIndex : Nat := 0
theorem q11EdgeS002G032082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G032082P01AtanArgument = q11EdgeS002G032082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G032082P01AtanArgument = N3.frac (5068675532487852814583) (495219387175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (495219387175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495219387174999999999 rfl
  have hInt5 : (0 : Int) * 495219387175000000000 ≤ (5068675532487852814583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5068675532487852814583 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G032082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G032082P01AtanMagnitude = N3.frac (5068675532487852814583) (495219387175000000000) := rfl
  have hInt8 : (495219387175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (495219387175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5068675532487852814583 : Int) * 495219387175000000000 = (5068675532487852814583 : Int) * 495219387175000000000 := rfl
  have hBridge11 : q11EdgeS002G032082P01AtanArgument = q11EdgeS002G032082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G032082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G032082P01AtanMagnitude = q11EdgeS002G032082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G032082P01AtanMagnitude = N3.frac (5068675532487852814583) (495219387175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (495219387175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495219387174999999999 rfl
  have hInt5 : (1 : Int) * 495219387175000000000 < (5068675532487852814583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4573456145312852814582 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G032082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (495219387175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5068675532487852814583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5068675532487852814583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 495219387175000000000 * (5068675532487852814583 : Int) = (495219387175000000000 : Int) * 1 * (5068675532487852814583 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G032082P01AtanMagnitude) = N3.frac (495219387175000000000) (5068675532487852814583) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G032082P01AtanReduced = N3.frac (495219387175000000000) (5068675532487852814583) := rfl
  have hInt14 : (5068675532487852814583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5068675532487852814583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (495219387175000000000 : Int) * 5068675532487852814583 = (495219387175000000000 : Int) * 5068675532487852814583 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G032082P01AtanMagnitude) = q11EdgeS002G032082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G032082P01AtanIndex_exact : atIdx q11EdgeS002G032082P01AtanReduced = q11EdgeS002G032082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G032082P01AtanReduced = N3.frac (495219387175000000000) (5068675532487852814583) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5068675532487852814583 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5068675532487852814582 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (495219387175000000000 : Int) * 8 < (1 : Int) * 5068675532487852814583 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106920435087852814582 rfl
  have hBridge13 : q11EdgeS002G032082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G032082P01AtanIndex]
theorem q11EdgeS002G032082P01AtanRatio_exact : (q11EdgeS002G032082P01AtanReduced - (q11EdgeS002G032082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G032082P01AtanReduced * ((q11EdgeS002G032082P01AtanIndex : Rat) / 4)) = q11EdgeS002G032082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G032082P01AtanReduced = N3.frac (495219387175000000000) (5068675532487852814583) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G032082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G032082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G032082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G032082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5068675532487852814583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5068675532487852814583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((495219387175000000000 : Int) * 1 - (0 : Int) * 5068675532487852814583) * (5068675532487852814583 : Int) = (495219387175000000000 : Int) * 5068675532487852814583 * 1 := rfl
  have hBridge16 : (q11EdgeS002G032082P01AtanReduced - ((q11EdgeS002G032082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (495219387175000000000) (5068675532487852814583) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5068675532487852814583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (495219387175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5068675532487852814583 * 1 := rfl
  have hBridge22 : (q11EdgeS002G032082P01AtanReduced * ((q11EdgeS002G032082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G032082P01AtanReduced * ((q11EdgeS002G032082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5068675532487852814583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5068675532487852814583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (495219387175000000000 : Int) * 1 * (5068675532487852814583 : Int) = (495219387175000000000 : Int) * 5068675532487852814583 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082P01AtanReduced - ((q11EdgeS002G032082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082P01AtanReduced * ((q11EdgeS002G032082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (495219387175000000000) (5068675532487852814583) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G032082P01AtanRatio = N3.frac (495219387175000000000) (5068675532487852814583) := rfl
  have hInt35 : (5068675532487852814583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5068675532487852814583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (495219387175000000000 : Int) * 5068675532487852814583 = (495219387175000000000 : Int) * 5068675532487852814583 := rfl
  have hBridge38 : ((q11EdgeS002G032082P01AtanReduced - ((q11EdgeS002G032082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082P01AtanReduced * ((q11EdgeS002G032082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G032082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G032082P01AtanDown_exact : rdn q11EdgeS002G032082P01AtanRatio = q11EdgeS002G032082P01AtanDown := by
  have hBridge1 : q11EdgeS002G032082P01AtanRatio = N3.frac (495219387175000000000) (5068675532487852814583) := rfl
  have hInt2 : 0 < (5068675532487852814583 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (107424409199 : Int) * 5068675532487852814583 ≤ (495219387175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83108922151933450983 rfl
  have hInt4 : (495219387175000000000 : Int) * 1099511627776 < ((107424409199 : Int)+1) * 5068675532487852814583 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4985566610335919363599 rfl
  have hBridge5 : (rdn q11EdgeS002G032082P01AtanRatio) = N3.frac (107424409199) 1099511627776 := root129_rdn_cert (107424409199 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082P01AtanDown = N3.frac (107424409199) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107424409199 : Int) * 1099511627776 = (107424409199 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G032082P01AtanRatio) = q11EdgeS002G032082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G032082P01AtanUp_exact : rup q11EdgeS002G032082P01AtanRatio = q11EdgeS002G032082P01AtanUp := by
  have hBridge1 : q11EdgeS002G032082P01AtanRatio = N3.frac (495219387175000000000) (5068675532487852814583) := rfl
  have hInt2 : 0 < (5068675532487852814583 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((107424409200 : Int)-1) * 5068675532487852814583 < (495219387175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83108922151933450982 rfl
  have hInt4 : (495219387175000000000 : Int) * 1099511627776 ≤ (107424409200 : Int) * 5068675532487852814583 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4985566610335919363600 rfl
  have hBridge5 : (rup q11EdgeS002G032082P01AtanRatio) = N3.frac (107424409200) 1099511627776 := root129_rup_cert (107424409200 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082P01AtanUp = N3.frac (6714025575) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107424409200 : Int) * 68719476736 = (6714025575 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G032082P01AtanRatio) = q11EdgeS002G032082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G032082P01AtanH0 : Rat := ((8919187843201405466009677497119381241968736246688900776209301739371576369717431955156829068574908249845880907736865315489253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G032082P01AtanH1 : Rat := ((2453030789752693812738257214250121806518934272269534039068072321143528803600159386206945864467699387 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G032082P01AtanH2 : Rat := ((1216137976280316793513228816673748356129176943690523683700453962742893437093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G032082P01AtanH3 : Rat := ((143622824263478794380675024447222330254445822657535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G032082P01AtanH4 : Rat := ((13194323982535133159373527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G032082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082P01AtanP1 : Rat := ((11540003691754195821601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G032082P01AtanP2 : Rat := ((133171685205700468611593446395902407418203201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G032082P01AtanP3 : Rat := ((1536801738910911030555921018413355859940195488610600491381363144801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G032082P01AtanP4 : Rat := ((17734697740526181062903702370028142055663860550047061751524569855170248956903531326646401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G032082P01AtanP5 : Rat := ((204658477397816924681304569968477752367941423718015329219324696522759063472313894930217166241664414906204708001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G032082P01AtanP6 : Rat := ((2361759584719599954673179960165200651209320088896121247699637385765775549394577883476163371763831470255943843851027242794508493329601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G032082P01AtanH6_exact : hsum (-q11EdgeS002G032082P01AtanDown ^ 2) 6 0 = q11EdgeS002G032082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G032082P01AtanDown = N3.frac (107424409199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107424409199 : Int) * (107424409199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11540003691754195821601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P01AtanDown ^ 2) = (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) := pow_two q11EdgeS002G032082P01AtanDown
  have hBridge8 : (q11EdgeS002G032082P01AtanDown ^ 2) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P01AtanDown ^ 2)) = N3.frac (-11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G032082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G032082P01AtanH5_exact : hsum (-q11EdgeS002G032082P01AtanDown ^ 2) 5 1 = q11EdgeS002G032082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G032082P01AtanDown = N3.frac (107424409199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107424409199 : Int) * (107424409199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11540003691754195821601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P01AtanDown ^ 2) = (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) := pow_two q11EdgeS002G032082P01AtanDown
  have hBridge8 : (q11EdgeS002G032082P01AtanDown ^ 2) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P01AtanDown ^ 2)) = N3.frac (-11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11540003691754195821601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P01AtanDown ^ 2)) * q11EdgeS002G032082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082P01AtanDown ^ 2)) * q11EdgeS002G032082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082P01AtanDown ^ 2)) * q11EdgeS002G032082P01AtanH6)) = q11EdgeS002G032082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P01AtanDown ^ 2) 5 0 q11EdgeS002G032082P01AtanH6 q11EdgeS002G032082P01AtanH5 q11EdgeS002G032082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3f9081ea4863e843 : q11EdgeS002G032082P01AtanH4 = N3.frac (13194323982535133159373527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G032082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P01AtanH4_exact : hsum (-q11EdgeS002G032082P01AtanDown ^ 2) 4 2 = q11EdgeS002G032082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G032082P01AtanDown = N3.frac (107424409199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107424409199 : Int) * (107424409199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11540003691754195821601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P01AtanDown ^ 2) = (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) := pow_two q11EdgeS002G032082P01AtanDown
  have hBridge8 : (q11EdgeS002G032082P01AtanDown ^ 2) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P01AtanDown ^ 2)) = N3.frac (-11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P01AtanH4 = N3.frac (13194323982535133159373527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3f9081ea4863e843
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11540003691754195821601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11540003691754195821601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P01AtanDown ^ 2)) * q11EdgeS002G032082P01AtanH5) = N3.frac (-11540003691754195821601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11540003691754195821601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13194323982535133159373527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082P01AtanDown ^ 2)) * q11EdgeS002G032082P01AtanH5)) = N3.frac (13194323982535133159373527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13194323982535133159373527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13194323982535133159373527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082P01AtanDown ^ 2)) * q11EdgeS002G032082P01AtanH5)) = q11EdgeS002G032082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P01AtanDown ^ 2) 4 1 q11EdgeS002G032082P01AtanH5 q11EdgeS002G032082P01AtanH4 q11EdgeS002G032082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_319b0baad242bbeb : q11EdgeS002G032082P01AtanH3 = N3.frac (143622824263478794380675024447222330254445822657535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G032082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P01AtanH3_exact : hsum (-q11EdgeS002G032082P01AtanDown ^ 2) 3 3 = q11EdgeS002G032082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G032082P01AtanDown = N3.frac (107424409199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107424409199 : Int) * (107424409199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11540003691754195821601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P01AtanDown ^ 2) = (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) := pow_two q11EdgeS002G032082P01AtanDown
  have hBridge8 : (q11EdgeS002G032082P01AtanDown ^ 2) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P01AtanDown ^ 2)) = N3.frac (-11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P01AtanH3 = N3.frac (143622824263478794380675024447222330254445822657535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_319b0baad242bbeb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P01AtanH4 = N3.frac (13194323982535133159373527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3f9081ea4863e843
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11540003691754195821601 : Int) * (13194323982535133159373527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-152262547468656360212824855955669813070214156727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P01AtanDown ^ 2)) * q11EdgeS002G032082P01AtanH4) = N3.frac (-152262547468656360212824855955669813070214156727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-152262547468656360212824855955669813070214156727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143622824263478794380675024447222330254445822657535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082P01AtanDown ^ 2)) * q11EdgeS002G032082P01AtanH4)) = N3.frac (143622824263478794380675024447222330254445822657535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143622824263478794380675024447222330254445822657535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143622824263478794380675024447222330254445822657535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082P01AtanDown ^ 2)) * q11EdgeS002G032082P01AtanH4)) = q11EdgeS002G032082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P01AtanDown ^ 2) 3 2 q11EdgeS002G032082P01AtanH4 q11EdgeS002G032082P01AtanH3 q11EdgeS002G032082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d109dc89d7f8555b : q11EdgeS002G032082P01AtanH2 = N3.frac (1216137976280316793513228816673748356129176943690523683700453962742893437093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G032082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P01AtanH2_exact : hsum (-q11EdgeS002G032082P01AtanDown ^ 2) 2 4 = q11EdgeS002G032082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G032082P01AtanDown = N3.frac (107424409199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107424409199 : Int) * (107424409199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11540003691754195821601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P01AtanDown ^ 2) = (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) := pow_two q11EdgeS002G032082P01AtanDown
  have hBridge8 : (q11EdgeS002G032082P01AtanDown ^ 2) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P01AtanDown ^ 2)) = N3.frac (-11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P01AtanH2 = N3.frac (1216137976280316793513228816673748356129176943690523683700453962742893437093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d109dc89d7f8555b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P01AtanH3 = N3.frac (143622824263478794380675024447222330254445822657535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_319b0baad242bbeb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11540003691754195821601 : Int) * (143622824263478794380675024447222330254445822657535 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1657407922220709377599270268218835067853879368856050855563826950578413535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P01AtanDown ^ 2)) * q11EdgeS002G032082P01AtanH3) = N3.frac (-1657407922220709377599270268218835067853879368856050855563826950578413535) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1657407922220709377599270268218835067853879368856050855563826950578413535 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216137976280316793513228816673748356129176943690523683700453962742893437093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082P01AtanDown ^ 2)) * q11EdgeS002G032082P01AtanH3)) = N3.frac (1216137976280316793513228816673748356129176943690523683700453962742893437093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216137976280316793513228816673748356129176943690523683700453962742893437093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216137976280316793513228816673748356129176943690523683700453962742893437093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082P01AtanDown ^ 2)) * q11EdgeS002G032082P01AtanH3)) = q11EdgeS002G032082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P01AtanDown ^ 2) 2 3 q11EdgeS002G032082P01AtanH3 q11EdgeS002G032082P01AtanH2 q11EdgeS002G032082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_47acfea64ad2eef3 : q11EdgeS002G032082P01AtanH1 = N3.frac (2453030789752693812738257214250121806518934272269534039068072321143528803600159386206945864467699387) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G032082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P01AtanH1_exact : hsum (-q11EdgeS002G032082P01AtanDown ^ 2) 1 5 = q11EdgeS002G032082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G032082P01AtanDown = N3.frac (107424409199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107424409199 : Int) * (107424409199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11540003691754195821601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P01AtanDown ^ 2) = (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) := pow_two q11EdgeS002G032082P01AtanDown
  have hBridge8 : (q11EdgeS002G032082P01AtanDown ^ 2) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P01AtanDown ^ 2)) = N3.frac (-11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P01AtanH1 = N3.frac (2453030789752693812738257214250121806518934272269534039068072321143528803600159386206945864467699387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_47acfea64ad2eef3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P01AtanH2 = N3.frac (1216137976280316793513228816673748356129176943690523683700453962742893437093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d109dc89d7f8555b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11540003691754195821601 : Int) * (1216137976280316793513228816673748356129176943690523683700453962742893437093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-14034236735957332427992856375710885847189451052399910220760735891134979676480449069575345944045893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P01AtanDown ^ 2)) * q11EdgeS002G032082P01AtanH2) = N3.frac (-14034236735957332427992856375710885847189451052399910220760735891134979676480449069575345944045893) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-14034236735957332427992856375710885847189451052399910220760735891134979676480449069575345944045893 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2453030789752693812738257214250121806518934272269534039068072321143528803600159386206945864467699387 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082P01AtanDown ^ 2)) * q11EdgeS002G032082P01AtanH2)) = N3.frac (2453030789752693812738257214250121806518934272269534039068072321143528803600159386206945864467699387) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2453030789752693812738257214250121806518934272269534039068072321143528803600159386206945864467699387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2453030789752693812738257214250121806518934272269534039068072321143528803600159386206945864467699387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082P01AtanDown ^ 2)) * q11EdgeS002G032082P01AtanH2)) = q11EdgeS002G032082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P01AtanDown ^ 2) 1 4 q11EdgeS002G032082P01AtanH2 q11EdgeS002G032082P01AtanH1 q11EdgeS002G032082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c0c380b500c8b445 : q11EdgeS002G032082P01AtanH0 = N3.frac (8919187843201405466009677497119381241968736246688900776209301739371576369717431955156829068574908249845880907736865315489253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G032082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P01AtanH0_exact : hsum (-q11EdgeS002G032082P01AtanDown ^ 2) 0 6 = q11EdgeS002G032082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G032082P01AtanDown = N3.frac (107424409199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107424409199 : Int) * (107424409199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11540003691754195821601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P01AtanDown ^ 2) = (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) := pow_two q11EdgeS002G032082P01AtanDown
  have hBridge8 : (q11EdgeS002G032082P01AtanDown ^ 2) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P01AtanDown ^ 2)) = N3.frac (-11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P01AtanH0 = N3.frac (8919187843201405466009677497119381241968736246688900776209301739371576369717431955156829068574908249845880907736865315489253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c0c380b500c8b445
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P01AtanH1 = N3.frac (2453030789752693812738257214250121806518934272269534039068072321143528803600159386206945864467699387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_47acfea64ad2eef3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11540003691754195821601 : Int) * (2453030789752693812738257214250121806518934272269534039068072321143528803600159386206945864467699387 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-28307984369732797148082433871054902583694325464358695748932931041767640570922784234892080540769336079523583148704749058587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P01AtanDown ^ 2)) * q11EdgeS002G032082P01AtanH1) = N3.frac (-28307984369732797148082433871054902583694325464358695748932931041767640570922784234892080540769336079523583148704749058587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-28307984369732797148082433871054902583694325464358695748932931041767640570922784234892080540769336079523583148704749058587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8919187843201405466009677497119381241968736246688900776209301739371576369717431955156829068574908249845880907736865315489253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082P01AtanDown ^ 2)) * q11EdgeS002G032082P01AtanH1)) = N3.frac (8919187843201405466009677497119381241968736246688900776209301739371576369717431955156829068574908249845880907736865315489253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8919187843201405466009677497119381241968736246688900776209301739371576369717431955156829068574908249845880907736865315489253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8919187843201405466009677497119381241968736246688900776209301739371576369717431955156829068574908249845880907736865315489253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082P01AtanDown ^ 2)) * q11EdgeS002G032082P01AtanH1)) = q11EdgeS002G032082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P01AtanDown ^ 2) 0 5 q11EdgeS002G032082P01AtanH1 q11EdgeS002G032082P01AtanH0 q11EdgeS002G032082P01AtanH1_exact hBridge33
theorem q11EdgeS002G032082P01AtanP0_exact : (q11EdgeS002G032082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G032082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G032082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c31ac2b5416b289a : q11EdgeS002G032082P01AtanP1 = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G032082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P01AtanP1_exact : (q11EdgeS002G032082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G032082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G032082P01AtanP1 = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c31ac2b5416b289a
  have hBridge2 : q11EdgeS002G032082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082P01AtanDown = N3.frac (107424409199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107424409199 : Int) * (107424409199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11540003691754195821601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P01AtanDown ^ 2) = (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) := pow_two q11EdgeS002G032082P01AtanDown
  have hBridge10 : (q11EdgeS002G032082P01AtanDown ^ 2) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11540003691754195821601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11540003691754195821601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P01AtanP0 * (q11EdgeS002G032082P01AtanDown ^ 2)) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11540003691754195821601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11540003691754195821601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P01AtanP0 * (q11EdgeS002G032082P01AtanDown ^ 2)) = q11EdgeS002G032082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P01AtanDown ^ 2) 0 q11EdgeS002G032082P01AtanP0 q11EdgeS002G032082P01AtanP1 q11EdgeS002G032082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_904d7cb7fd4c470b : q11EdgeS002G032082P01AtanP2 = N3.frac (133171685205700468611593446395902407418203201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G032082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P01AtanP2_exact : (q11EdgeS002G032082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G032082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G032082P01AtanP2 = N3.frac (133171685205700468611593446395902407418203201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_904d7cb7fd4c470b
  have hBridge2 : q11EdgeS002G032082P01AtanP1 = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c31ac2b5416b289a
  have hBridge3 : q11EdgeS002G032082P01AtanDown = N3.frac (107424409199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107424409199 : Int) * (107424409199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11540003691754195821601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P01AtanDown ^ 2) = (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) := pow_two q11EdgeS002G032082P01AtanDown
  have hBridge10 : (q11EdgeS002G032082P01AtanDown ^ 2) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11540003691754195821601 : Int) * (11540003691754195821601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (133171685205700468611593446395902407418203201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P01AtanP1 * (q11EdgeS002G032082P01AtanDown ^ 2)) = N3.frac (133171685205700468611593446395902407418203201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133171685205700468611593446395902407418203201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (133171685205700468611593446395902407418203201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P01AtanP1 * (q11EdgeS002G032082P01AtanDown ^ 2)) = q11EdgeS002G032082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P01AtanDown ^ 2) 1 q11EdgeS002G032082P01AtanP1 q11EdgeS002G032082P01AtanP2 q11EdgeS002G032082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7295ff2e16db9dd0 : q11EdgeS002G032082P01AtanP3 = N3.frac (1536801738910911030555921018413355859940195488610600491381363144801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G032082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P01AtanP3_exact : (q11EdgeS002G032082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G032082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G032082P01AtanP3 = N3.frac (1536801738910911030555921018413355859940195488610600491381363144801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7295ff2e16db9dd0
  have hBridge2 : q11EdgeS002G032082P01AtanP2 = N3.frac (133171685205700468611593446395902407418203201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_904d7cb7fd4c470b
  have hBridge3 : q11EdgeS002G032082P01AtanDown = N3.frac (107424409199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107424409199 : Int) * (107424409199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11540003691754195821601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P01AtanDown ^ 2) = (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) := pow_two q11EdgeS002G032082P01AtanDown
  have hBridge10 : (q11EdgeS002G032082P01AtanDown ^ 2) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133171685205700468611593446395902407418203201 : Int) * (11540003691754195821601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1536801738910911030555921018413355859940195488610600491381363144801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P01AtanP2 * (q11EdgeS002G032082P01AtanDown ^ 2)) = N3.frac (1536801738910911030555921018413355859940195488610600491381363144801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1536801738910911030555921018413355859940195488610600491381363144801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1536801738910911030555921018413355859940195488610600491381363144801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P01AtanP2 * (q11EdgeS002G032082P01AtanDown ^ 2)) = q11EdgeS002G032082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P01AtanDown ^ 2) 2 q11EdgeS002G032082P01AtanP2 q11EdgeS002G032082P01AtanP3 q11EdgeS002G032082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3fa4953556a06f7e : q11EdgeS002G032082P01AtanP4 = N3.frac (17734697740526181062903702370028142055663860550047061751524569855170248956903531326646401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G032082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P01AtanP4_exact : (q11EdgeS002G032082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G032082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G032082P01AtanP4 = N3.frac (17734697740526181062903702370028142055663860550047061751524569855170248956903531326646401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3fa4953556a06f7e
  have hBridge2 : q11EdgeS002G032082P01AtanP3 = N3.frac (1536801738910911030555921018413355859940195488610600491381363144801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7295ff2e16db9dd0
  have hBridge3 : q11EdgeS002G032082P01AtanDown = N3.frac (107424409199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107424409199 : Int) * (107424409199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11540003691754195821601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P01AtanDown ^ 2) = (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) := pow_two q11EdgeS002G032082P01AtanDown
  have hBridge10 : (q11EdgeS002G032082P01AtanDown ^ 2) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1536801738910911030555921018413355859940195488610600491381363144801 : Int) * (11540003691754195821601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (17734697740526181062903702370028142055663860550047061751524569855170248956903531326646401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P01AtanP3 * (q11EdgeS002G032082P01AtanDown ^ 2)) = N3.frac (17734697740526181062903702370028142055663860550047061751524569855170248956903531326646401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17734697740526181062903702370028142055663860550047061751524569855170248956903531326646401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (17734697740526181062903702370028142055663860550047061751524569855170248956903531326646401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P01AtanP3 * (q11EdgeS002G032082P01AtanDown ^ 2)) = q11EdgeS002G032082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P01AtanDown ^ 2) 3 q11EdgeS002G032082P01AtanP3 q11EdgeS002G032082P01AtanP4 q11EdgeS002G032082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1c5be6e9d4bbd8dd : q11EdgeS002G032082P01AtanP5 = N3.frac (204658477397816924681304569968477752367941423718015329219324696522759063472313894930217166241664414906204708001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G032082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P01AtanP5_exact : (q11EdgeS002G032082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G032082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G032082P01AtanP5 = N3.frac (204658477397816924681304569968477752367941423718015329219324696522759063472313894930217166241664414906204708001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1c5be6e9d4bbd8dd
  have hBridge2 : q11EdgeS002G032082P01AtanP4 = N3.frac (17734697740526181062903702370028142055663860550047061751524569855170248956903531326646401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3fa4953556a06f7e
  have hBridge3 : q11EdgeS002G032082P01AtanDown = N3.frac (107424409199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107424409199 : Int) * (107424409199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11540003691754195821601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P01AtanDown ^ 2) = (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) := pow_two q11EdgeS002G032082P01AtanDown
  have hBridge10 : (q11EdgeS002G032082P01AtanDown ^ 2) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17734697740526181062903702370028142055663860550047061751524569855170248956903531326646401 : Int) * (11540003691754195821601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (204658477397816924681304569968477752367941423718015329219324696522759063472313894930217166241664414906204708001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P01AtanP4 * (q11EdgeS002G032082P01AtanDown ^ 2)) = N3.frac (204658477397816924681304569968477752367941423718015329219324696522759063472313894930217166241664414906204708001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (204658477397816924681304569968477752367941423718015329219324696522759063472313894930217166241664414906204708001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (204658477397816924681304569968477752367941423718015329219324696522759063472313894930217166241664414906204708001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P01AtanP4 * (q11EdgeS002G032082P01AtanDown ^ 2)) = q11EdgeS002G032082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P01AtanDown ^ 2) 4 q11EdgeS002G032082P01AtanP4 q11EdgeS002G032082P01AtanP5 q11EdgeS002G032082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cce1611dd88db10f : q11EdgeS002G032082P01AtanP6 = N3.frac (2361759584719599954673179960165200651209320088896121247699637385765775549394577883476163371763831470255943843851027242794508493329601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G032082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P01AtanP6_exact : (q11EdgeS002G032082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G032082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G032082P01AtanP6 = N3.frac (2361759584719599954673179960165200651209320088896121247699637385765775549394577883476163371763831470255943843851027242794508493329601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cce1611dd88db10f
  have hBridge2 : q11EdgeS002G032082P01AtanP5 = N3.frac (204658477397816924681304569968477752367941423718015329219324696522759063472313894930217166241664414906204708001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1c5be6e9d4bbd8dd
  have hBridge3 : q11EdgeS002G032082P01AtanDown = N3.frac (107424409199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107424409199 : Int) * (107424409199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11540003691754195821601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P01AtanDown ^ 2) = (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanDown) := pow_two q11EdgeS002G032082P01AtanDown
  have hBridge10 : (q11EdgeS002G032082P01AtanDown ^ 2) = N3.frac (11540003691754195821601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (204658477397816924681304569968477752367941423718015329219324696522759063472313894930217166241664414906204708001 : Int) * (11540003691754195821601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2361759584719599954673179960165200651209320088896121247699637385765775549394577883476163371763831470255943843851027242794508493329601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P01AtanP5 * (q11EdgeS002G032082P01AtanDown ^ 2)) = N3.frac (2361759584719599954673179960165200651209320088896121247699637385765775549394577883476163371763831470255943843851027242794508493329601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2361759584719599954673179960165200651209320088896121247699637385765775549394577883476163371763831470255943843851027242794508493329601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2361759584719599954673179960165200651209320088896121247699637385765775549394577883476163371763831470255943843851027242794508493329601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P01AtanP5 * (q11EdgeS002G032082P01AtanDown ^ 2)) = q11EdgeS002G032082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P01AtanDown ^ 2) 5 q11EdgeS002G032082P01AtanP5 q11EdgeS002G032082P01AtanP6 q11EdgeS002G032082P01AtanP5_exact hBridge19
def q11EdgeS002G032082P01AtanSeries : QI := ⟨((15058138586246612670369255504569706935237287380353544763950994731375916885989319932189302256215440579135809009081962411397292826153593487027981277570458905293401 : Rat) / (45045 * 2 ^ 520)), ((15058138586388990048470685324421811289660235433124350844626083142403227064923573681708211721120636049240557773345001334289251244215867267344731432119318305492391 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G032082P01AtanShifted : QI := ⟨((15058138586246612670369255504569706935237287380353544763950994731375916885989319932189302256215440579135809009081962411397292826153593487027981277570458905293401 : Rat) / (45045 * 2 ^ 520)), ((15058138586388990048470685324421811289660235433124350844626083142403227064923573681708211721120636049240557773345001334289251244215867267344731432119318305492391 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G032082P01AtanPositive : QI := ⟨((4345063395237597470092061427972871193582003288076219317989565072390125941958240576155643542881640143308341572220425543383669926721251929271531315153945219635192822111712405557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4345063395240313103081458321404602658749074580123860299174616851064531958486364198397931015542573905139136870068116640146600590763321305615114528090775310935209864133672343499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G032082P01AtanValue : QI := ⟨((50625758909 : Rat) / 34359738368), ((810012142545 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_51806482ef8ae498 : q11EdgeS002G032082P01AtanSeries.lo = N3.frac (15058138586246612670369255504569706935237287380353544763950994731375916885989319932189302256215440579135809009081962411397292826153593487027981277570458905293401) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc51ad22172a51aa : q11EdgeS002G032082P01AtanSeries.hi = N3.frac (15058138586388990048470685324421811289660235433124350844626083142403227064923573681708211721120636049240557773345001334289251244215867267344731432119318305492391) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P01AtanSeries_exact : atser q11EdgeS002G032082P01AtanRatio = q11EdgeS002G032082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G032082P01AtanRatio q11EdgeS002G032082P01AtanDown q11EdgeS002G032082P01AtanUp q11EdgeS002G032082P01AtanH0 q11EdgeS002G032082P01AtanP6 q11EdgeS002G032082P01AtanSeries
    q11EdgeS002G032082P01AtanDown_exact q11EdgeS002G032082P01AtanUp_exact q11EdgeS002G032082P01AtanH0_exact q11EdgeS002G032082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P01AtanDown = N3.frac (107424409199) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G032082P01AtanUp = N3.frac (6714025575) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G032082P01AtanH0 = N3.frac (8919187843201405466009677497119381241968736246688900776209301739371576369717431955156829068574908249845880907736865315489253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c0c380b500c8b445
  have hBridge7 : q11EdgeS002G032082P01AtanP6 = N3.frac (2361759584719599954673179960165200651209320088896121247699637385765775549394577883476163371763831470255943843851027242794508493329601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cce1611dd88db10f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (107424409199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107424409199 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G032082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (107424409199 : Int) * (8919187843201405466009677497119381241968736246688900776209301739371576369717431955156829068574908249845880907736865315489253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (958138484590814030952538881144574554290934354929211885835016754120314669050204322354205824081888975615324839317346584668667747158838347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanH0) = N3.frac (958138484590814030952538881144574554290934354929211885835016754120314669050204322354205824081888975615324839317346584668667747158838347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (107424409199 : Int) * (2361759584719599954673179960165200651209320088896121247699637385765775549394577883476163371763831470255943843851027242794508493329601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (253710628058578613206393536351353034395451275432147985116804283972421290587752171266418714610933394248848308743817710526454004657520019803399599 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanP6) = N3.frac (253710628058578613206393536351353034395451275432147985116804283972421290587752171266418714610933394248848308743817710526454004657520019803399599) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (253710628058578613206393536351353034395451275432147985116804283972421290587752171266418714610933394248848308743817710526454004657520019803399599 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (253710628058578613206393536351353034395451275432147985116804283972421290587752171266418714610933394248848308743817710526454004657520019803399599 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanP6) / (13 : Rat)) = N3.frac (253710628058578613206393536351353034395451275432147985116804283972421290587752171266418714610933394248848308743817710526454004657520019803399599) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((958138484590814030952538881144574554290934354929211885835016754120314669050204322354205824081888975615324839317346584668667747158838347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (253710628058578613206393536351353034395451275432147985116804283972421290587752171266418714610933394248848308743817710526454004657520019803399599 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15058138586246612670369255504569706935237287380353544763950994731375916885989319932189302256215440579135809009081962411397292826153593487027981277570458905293401 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanH0) - ((q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanP6) / (13 : Rat))) = N3.frac (15058138586246612670369255504569706935237287380353544763950994731375916885989319932189302256215440579135809009081962411397292826153593487027981277570458905293401) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((958138484590814030952538881144574554290934354929211885835016754120314669050204322354205824081888975615324839317346584668667747158838347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (253710628058578613206393536351353034395451275432147985116804283972421290587752171266418714610933394248848308743817710526454004657520019803399599 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15058138586248370885021701454359227242444202256881905241289739516912776339677248811733075378762316860828062777504106930176887482887541813280257891307696464514471 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanH0) + ((q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanP6) / (13 : Rat))) = N3.frac (15058138586248370885021701454359227242444202256881905241289739516912776339677248811733075378762316860828062777504106930176887482887541813280257891307696464514471) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6714025575 : Int) * 1099511627776 - (107424409199 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G032082P01AtanUp - q11EdgeS002G032082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15058138586248370885021701454359227242444202256881905241289739516912776339677248811733075378762316860828062777504106930176887482887541813280257891307696464514471 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15058138586388990048470685324421811289660235433124350844626083142403227064923573681708211721120636049240557773345001334289251244215867267344731432119318305492391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanH0) + ((q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G032082P01AtanUp - q11EdgeS002G032082P01AtanDown)) = N3.frac (15058138586388990048470685324421811289660235433124350844626083142403227064923573681708211721120636049240557773345001334289251244215867267344731432119318305492391) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G032082P01AtanSeries.lo = N3.frac (15058138586246612670369255504569706935237287380353544763950994731375916885989319932189302256215440579135809009081962411397292826153593487027981277570458905293401) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51806482ef8ae498
  have hBridge52 : q11EdgeS002G032082P01AtanSeries.hi = N3.frac (15058138586388990048470685324421811289660235433124350844626083142403227064923573681708211721120636049240557773345001334289251244215867267344731432119318305492391) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc51ad22172a51aa
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15058138586246612670369255504569706935237287380353544763950994731375916885989319932189302256215440579135809009081962411397292826153593487027981277570458905293401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15058138586246612670369255504569706935237287380353544763950994731375916885989319932189302256215440579135809009081962411397292826153593487027981277570458905293401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanH0) - ((q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanP6) / (13 : Rat))) = q11EdgeS002G032082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15058138586388990048470685324421811289660235433124350844626083142403227064923573681708211721120636049240557773345001334289251244215867267344731432119318305492391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15058138586388990048470685324421811289660235433124350844626083142403227064923573681708211721120636049240557773345001334289251244215867267344731432119318305492391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanH0) + ((q11EdgeS002G032082P01AtanDown * q11EdgeS002G032082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G032082P01AtanUp - q11EdgeS002G032082P01AtanDown)) = q11EdgeS002G032082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a20cae2337d62740 : q11EdgeS002G032082P01AtanShifted.lo = N3.frac (15058138586246612670369255504569706935237287380353544763950994731375916885989319932189302256215440579135809009081962411397292826153593487027981277570458905293401) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_06fa28d17616d8de : q11EdgeS002G032082P01AtanShifted.hi = N3.frac (15058138586388990048470685324421811289660235433124350844626083142403227064923573681708211721120636049240557773345001334289251244215867267344731432119318305492391) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P01AtanShifted_exact : atanS q11EdgeS002G032082P01AtanReduced = q11EdgeS002G032082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G032082P01AtanReduced q11EdgeS002G032082P01AtanRatio q11EdgeS002G032082P01AtanIndex q11EdgeS002G032082P01AtanSeries q11EdgeS002G032082P01AtanShifted
    q11EdgeS002G032082P01AtanIndex_exact q11EdgeS002G032082P01AtanRatio_exact q11EdgeS002G032082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P01AtanSeries.lo = N3.frac (15058138586246612670369255504569706935237287380353544763950994731375916885989319932189302256215440579135809009081962411397292826153593487027981277570458905293401) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51806482ef8ae498
  have hBridge5 : q11EdgeS002G032082P01AtanSeries.hi = N3.frac (15058138586388990048470685324421811289660235433124350844626083142403227064923573681708211721120636049240557773345001334289251244215867267344731432119318305492391) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc51ad22172a51aa
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15058138586246612670369255504569706935237287380353544763950994731375916885989319932189302256215440579135809009081962411397292826153593487027981277570458905293401 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15058138586246612670369255504569706935237287380353544763950994731375916885989319932189302256215440579135809009081962411397292826153593487027981277570458905293401 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G032082P01AtanSeries.lo) = N3.frac (15058138586246612670369255504569706935237287380353544763950994731375916885989319932189302256215440579135809009081962411397292826153593487027981277570458905293401) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15058138586388990048470685324421811289660235433124350844626083142403227064923573681708211721120636049240557773345001334289251244215867267344731432119318305492391 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15058138586388990048470685324421811289660235433124350844626083142403227064923573681708211721120636049240557773345001334289251244215867267344731432119318305492391 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G032082P01AtanSeries.hi) = N3.frac (15058138586388990048470685324421811289660235433124350844626083142403227064923573681708211721120636049240557773345001334289251244215867267344731432119318305492391) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G032082P01AtanShifted.lo = N3.frac (15058138586246612670369255504569706935237287380353544763950994731375916885989319932189302256215440579135809009081962411397292826153593487027981277570458905293401) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a20cae2337d62740
  have hBridge17 : q11EdgeS002G032082P01AtanShifted.hi = N3.frac (15058138586388990048470685324421811289660235433124350844626083142403227064923573681708211721120636049240557773345001334289251244215867267344731432119318305492391) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06fa28d17616d8de
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (15058138586246612670369255504569706935237287380353544763950994731375916885989319932189302256215440579135809009081962411397292826153593487027981277570458905293401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15058138586246612670369255504569706935237287380353544763950994731375916885989319932189302256215440579135809009081962411397292826153593487027981277570458905293401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G032082P01AtanSeries.lo) = q11EdgeS002G032082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (15058138586388990048470685324421811289660235433124350844626083142403227064923573681708211721120636049240557773345001334289251244215867267344731432119318305492391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15058138586388990048470685324421811289660235433124350844626083142403227064923573681708211721120636049240557773345001334289251244215867267344731432119318305492391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G032082P01AtanSeries.hi) = q11EdgeS002G032082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G032082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_02a4a1b2a25d6782 : q11EdgeS002G032082P01AtanPositive.lo = N3.frac (4345063395237597470092061427972871193582003288076219317989565072390125941958240576155643542881640143308341572220425543383669926721251929271531315153945219635192822111712405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0cbe751fa3c6140a : q11EdgeS002G032082P01AtanPositive.hi = N3.frac (4345063395240313103081458321404602658749074580123860299174616851064531958486364198397931015542573905139136870068116640146600590763321305615114528090775310935209864133672343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P01AtanPositive_exact : atanP q11EdgeS002G032082P01AtanMagnitude = q11EdgeS002G032082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G032082P01AtanMagnitude q11EdgeS002G032082P01AtanReduced q11EdgeS002G032082P01AtanShifted q11EdgeS002G032082P01AtanPositive
    q11EdgeS002G032082P01AtanReduced_exact q11EdgeS002G032082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P01AtanMagnitude = N3.frac (5068675532487852814583) (495219387175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (495219387175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495219387174999999999 rfl
  have hInt7 : (1 : Int) * 495219387175000000000 < (5068675532487852814583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4573456145312852814582 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G032082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G032082P01AtanShifted.lo = N3.frac (15058138586246612670369255504569706935237287380353544763950994731375916885989319932189302256215440579135809009081962411397292826153593487027981277570458905293401) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a20cae2337d62740
  have hBridge24 : q11EdgeS002G032082P01AtanShifted.hi = N3.frac (15058138586388990048470685324421811289660235433124350844626083142403227064923573681708211721120636049240557773345001334289251244215867267344731432119318305492391) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06fa28d17616d8de
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15058138586388990048470685324421811289660235433124350844626083142403227064923573681708211721120636049240557773345001334289251244215867267344731432119318305492391 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4345063395237597470092061427972871193582003288076219317989565072390125941958240576155643542881640143308341572220425543383669926721251929271531315153945219635192822111712405557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082P01AtanShifted.hi) = N3.frac (4345063395237597470092061427972871193582003288076219317989565072390125941958240576155643542881640143308341572220425543383669926721251929271531315153945219635192822111712405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15058138586246612670369255504569706935237287380353544763950994731375916885989319932189302256215440579135809009081962411397292826153593487027981277570458905293401 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4345063395240313103081458321404602658749074580123860299174616851064531958486364198397931015542573905139136870068116640146600590763321305615114528090775310935209864133672343499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082P01AtanShifted.lo) = N3.frac (4345063395240313103081458321404602658749074580123860299174616851064531958486364198397931015542573905139136870068116640146600590763321305615114528090775310935209864133672343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G032082P01AtanPositive.lo = N3.frac (4345063395237597470092061427972871193582003288076219317989565072390125941958240576155643542881640143308341572220425543383669926721251929271531315153945219635192822111712405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02a4a1b2a25d6782
  have hBridge46 : q11EdgeS002G032082P01AtanPositive.hi = N3.frac (4345063395240313103081458321404602658749074580123860299174616851064531958486364198397931015542573905139136870068116640146600590763321305615114528090775310935209864133672343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0cbe751fa3c6140a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4345063395237597470092061427972871193582003288076219317989565072390125941958240576155643542881640143308341572220425543383669926721251929271531315153945219635192822111712405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4345063395237597470092061427972871193582003288076219317989565072390125941958240576155643542881640143308341572220425543383669926721251929271531315153945219635192822111712405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082P01AtanShifted.hi) = q11EdgeS002G032082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4345063395240313103081458321404602658749074580123860299174616851064531958486364198397931015542573905139136870068116640146600590763321305615114528090775310935209864133672343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4345063395240313103081458321404602658749074580123860299174616851064531958486364198397931015542573905139136870068116640146600590763321305615114528090775310935209864133672343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082P01AtanShifted.lo) = q11EdgeS002G032082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G032082P01AtanValue_exact : atanI q11EdgeS002G032082P01AtanArgument = q11EdgeS002G032082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G032082P01AtanArgument q11EdgeS002G032082P01AtanMagnitude q11EdgeS002G032082P01AtanPositive q11EdgeS002G032082P01AtanValue
    q11EdgeS002G032082P01AtanMagnitude_exact q11EdgeS002G032082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P01AtanArgument = N3.frac (5068675532487852814583) (495219387175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (495219387175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495219387174999999999 rfl
  have hInt7 : (0 : Int) * 495219387175000000000 ≤ (5068675532487852814583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5068675532487852814583 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G032082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082P01AtanPositive.lo = N3.frac (4345063395237597470092061427972871193582003288076219317989565072390125941958240576155643542881640143308341572220425543383669926721251929271531315153945219635192822111712405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02a4a1b2a25d6782
  have hBridge10 : q11EdgeS002G032082P01AtanPositive.hi = N3.frac (4345063395240313103081458321404602658749074580123860299174616851064531958486364198397931015542573905139136870068116640146600590763321305615114528090775310935209864133672343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0cbe751fa3c6140a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1620024285088 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4345063395237597470092061427972871193582003288076219317989565072390125941958240576155643542881640143308341572220425543383669926721251929271531315153945219635192822111712405557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2521527102345592928181392781906580009419074666503544069347078147940426024972431786368941937642977728887564507223663870558943826707151404545182803220494956480112748749737951232 rfl
  have hInt13 : (4345063395237597470092061427972871193582003288076219317989565072390125941958240576155643542881640143308341572220425543383669926721251929271531315153945219635192822111712405557 : Int) * 1099511627776 < ((1620024285088 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 427470496308041282513489815965404066812898152776652999498419045577380912208539520125396088533429326289669306506854997413259999715036746056560867284773881919887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G032082P01AtanPositive.lo) = N3.frac (1620024285088) 1099511627776 := root129_rdn_cert (1620024285088 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1620024285090 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4345063395240313103081458321404602658749074580123860299174616851064531958486364198397931015542573905139136870068116640146600590763321305615114528090775310935209864133672343499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2558399552305941963127176179998596047128321210845417649641823697187783062366278607030982506159406494871917818525763799707031727339288762625514279535659968185878453218101428223 rfl
  have hInt17 : (4345063395240313103081458321404602658749074580123860299174616851064531958486364198397931015542573905139136870068116640146600590763321305615114528090775310935209864133672343499 : Int) * 1099511627776 ≤ (1620024285090 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 390598046347692247567706417873388029103651608434779419203673496330023874814692699463355520017000560305315995204755068265172099082899387976229390969608870214121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G032082P01AtanPositive.hi) = N3.frac (1620024285090) 1099511627776 := root129_rup_cert (1620024285090 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G032082P01AtanValue.lo = N3.frac (50625758909) (34359738368) := rfl
  have hBridge20 : q11EdgeS002G032082P01AtanValue.hi = N3.frac (810012142545) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1620024285088 : Int) * 34359738368 = (50625758909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G032082P01AtanPositive.lo) = q11EdgeS002G032082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1620024285090 : Int) * 549755813888 = (810012142545 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G032082P01AtanPositive.hi) = q11EdgeS002G032082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G032082P01 : EV := ⟨⟨((-336240169179 : Rat) / 1099511627776), ((-42030021147 : Rat) / 137438953472)⟩, ⟨((774148995367 : Rat) / 1099511627776), ((96768624421 : Rat) / 137438953472)⟩, ⟨((50625758909 : Rat) / 34359738368), ((810012142545 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G032082P01AtU_exact : edge q11EdgeS002G032082P01U q11EdgeS002G032082Y = q11EdgeS002G032082P01 := by
  refine q11Edge082_exact q11EdgeS002G032082P01U q11EdgeS002G032082Y q11EdgeS002G032082P01LogArgument q11EdgeS002G032082P01AtanArgument q11EdgeS002G032082P01LogValue q11EdgeS002G032082P01AtanValue q11EdgeS002G032082P01
    q11EdgeS002G032082P01LogArgument_exact q11EdgeS002G032082P01AtanArgument_exact q11EdgeS002G032082P01LogValue_exact q11EdgeS002G032082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P01U = N3.frac (5068675532487852814583) (2518706145301118022500) := rfl
  have hBridge5 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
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
  have hInt17 : 0 < (2518706145301118022500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2518706145301118022499 rfl
  have hInt18 : (0 : Int) * 2518706145301118022500 ≤ (5068675532487852814583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5068675532487852814583 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G032082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007482458120447209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007482458120447208 rfl
  have hInt22 : (0 : Int) * 1007482458120447209 ≤ (198087754870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198087754870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G032082P01LogValue.lo = N3.frac (774148995367) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G032082P01LogValue.hi = N3.frac (96768624421) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (774148995367 : Int) * (1099511627776 : Int) = (774148995367 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P01LogValue.lo) = N3.frac (774148995367) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (96768624421 : Int) * (137438953472 : Int) = (96768624421 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P01LogValue.hi) = N3.frac (96768624421) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G032082P01AtanValue.lo = N3.frac (50625758909) (34359738368) := rfl
  have hBridge37 : q11EdgeS002G032082P01AtanValue.hi = N3.frac (810012142545) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((774148995367 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-325362632409 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P01LogValue.lo) - (1 : Rat)) = N3.frac (-325362632409) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2518706145301118022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2769346693709446650591665192960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5068675532487852814583 : Int) * (-325362632409 : Int) * (2769346693709446650591665192960000 : Int) = (-1649157614077337592568864663620447 : Int) * 2518706145301118022500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P01LogValue.lo) - (1 : Rat))) = N3.frac (-1649157614077337592568864663620447) (2769346693709446650591665192960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (270444013057563149471842304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (198087754870000000 : Int) * (50625758909 : Int) * (270444013057563149471842304 : Int) = (78346429069325864350234375 : Int) * 1007482458120447209 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS002G032082Y * q11EdgeS002G032082P01AtanValue.lo) = N3.frac (78346429069325864350234375) (270444013057563149471842304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2769346693709446650591665192960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (270444013057563149471842304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2769346693709446650591665192960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1649157614077337592568864663620447 : Int) * 270444013057563149471842304 + (78346429069325864350234375 : Int) * 2769346693709446650591665192960000) * (2769346693709446650591665192960000 : Int) = (-846890180407440741622464663620447 : Int) * 2769346693709446650591665192960000 * 270444013057563149471842304 := rfl
  have hBridge57 : ((q11EdgeS002G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P01AtanValue.lo)) = N3.frac (-846890180407440741622464663620447) (2769346693709446650591665192960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((96768624421 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-40670329051 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P01LogValue.hi) - (1 : Rat)) = N3.frac (-40670329051) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2518706145301118022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (346168336713680831323958149120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5068675532487852814583 : Int) * (-40670329051 : Int) * (346168336713680831323958149120000 : Int) = (-206144701759033614629547101350733 : Int) * 2518706145301118022500 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P01LogValue.hi) - (1 : Rat))) = N3.frac (-206144701759033614629547101350733) (346168336713680831323958149120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4327104208921010391549476864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (198087754870000000 : Int) * (810012142545 : Int) * (4327104208921010391549476864 : Int) = (1253542865110761390188671875 : Int) * 1007482458120447209 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G032082Y * q11EdgeS002G032082P01AtanValue.hi) = N3.frac (1253542865110761390188671875) (4327104208921010391549476864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (346168336713680831323958149120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4327104208921010391549476864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (346168336713680831323958149120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-206144701759033614629547101350733 : Int) * 4327104208921010391549476864 + (1253542865110761390188671875 : Int) * 346168336713680831323958149120000) * (346168336713680831323958149120000 : Int) = (-105861272550172703414453351350733 : Int) * 346168336713680831323958149120000 * 4327104208921010391549476864 := rfl
  have hBridge77 : ((q11EdgeS002G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P01AtanValue.hi)) = N3.frac (-105861272550172703414453351350733) (346168336713680831323958149120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2769346693709446650591665192960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-336240169179 : Int) * 2769346693709446650591665192960000 ≤ (-846890180407440741622464663620447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 873164141839647381838109373104128 rfl
  have hInt80 : (-846890180407440741622464663620447 : Int) * 1099511627776 < ((-336240169179 : Int)+1) * 2769346693709446650591665192960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1896182551869799268753555819855871 rfl
  have hBridge81 : (rdn ((q11EdgeS002G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P01AtanValue.lo))) = N3.frac (-336240169179) 1099511627776 := root129_rdn_cert (-336240169179 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (346168336713680831323958149120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-336240169176 : Int)-1) * 346168336713680831323958149120000 < (-105861272550172703414453351350733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249567173601611444513704553480191 rfl
  have hInt84 : (-105861272550172703414453351350733 : Int) * 1099511627776 ≤ (-336240169176 : Int) * 346168336713680831323958149120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96601163112069386810253595639808 rfl
  have hBridge85 : (rup ((q11EdgeS002G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P01AtanValue.hi))) = N3.frac (-336240169176) 1099511627776 := root129_rup_cert (-336240169176 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G032082P01.g.lo = N3.frac (-336240169179) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-336240169179 : Int) * 1099511627776 = (-336240169179 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P01AtanValue.lo))) = q11EdgeS002G032082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G032082P01.g.hi = N3.frac (-42030021147) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-336240169176 : Int) * 137438953472 = (-42030021147 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P01AtanValue.hi))) = q11EdgeS002G032082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G032082P01.l.lo = N3.frac (774148995367) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (774148995367 : Int) * 1099511627776 = (774148995367 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P01LogValue.lo) = q11EdgeS002G032082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G032082P01.l.hi = N3.frac (96768624421) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (96768624421 : Int) * 137438953472 = (96768624421 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P01LogValue.hi) = q11EdgeS002G032082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G032082P01.a.lo = N3.frac (50625758909) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (50625758909 : Int) * 34359738368 = (50625758909 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS002G032082P01AtanValue.lo = q11EdgeS002G032082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G032082P01.a.hi = N3.frac (810012142545) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (810012142545 : Int) * 549755813888 = (810012142545 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G032082P01AtanValue.hi = q11EdgeS002G032082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G032082P01_exact : edge (q11EdgeS002G032082X - pinnedEdge 1) q11EdgeS002G032082Y = q11EdgeS002G032082P01 := by
  rw [q11EdgeS002G032082P01U_exact]
  exact q11EdgeS002G032082P01AtU_exact

end Li2Lean.P0.Q11Data
end
