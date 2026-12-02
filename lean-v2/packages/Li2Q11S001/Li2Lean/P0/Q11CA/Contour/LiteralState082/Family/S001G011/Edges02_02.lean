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
def q11EdgeS001G011082P02U : Rat := ((9526922345214555402029 : Rat) / 5007809373708773605000)
def q11EdgeS001G011082P02LogArgument : Rat := ((90967015055079302642609610896549825817316841 : Rat) / 25078154723405459334410359353144696025000000)
def q11EdgeS001G011082P02AtanArgument : Rat := ((9526922345214555402029 : Rat) / 452510423450000000000)
theorem q11EdgeS001G011082P02U_exact : q11EdgeS001G011082X - pinnedEdge 2 = q11EdgeS001G011082P02U := by
  have hBridge1 : q11EdgeS001G011082X = N3.frac (12030827032068942204529) (5007809373708773605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030827032068942204529 : Int) * 32 - (16 : Int) * 5007809373708773605000) * (5007809373708773605000 : Int) = (9526922345214555402029 : Int) * 5007809373708773605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G011082X - pinnedEdge 2) = N3.frac (9526922345214555402029) (5007809373708773605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G011082P02U = N3.frac (9526922345214555402029) (5007809373708773605000) := rfl
  have hInt9 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9526922345214555402029 : Int) * 5007809373708773605000 = (9526922345214555402029 : Int) * 5007809373708773605000 := rfl
  have hBridge12 : (q11EdgeS001G011082X - pinnedEdge 2) = q11EdgeS001G011082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G011082P02LogArgument_exact : q11EdgeS001G011082P02U ^ 2 + q11EdgeS001G011082Y ^ 2 = q11EdgeS001G011082P02LogArgument := by
  have hBridge1 : q11EdgeS001G011082P02U = N3.frac (9526922345214555402029) (5007809373708773605000) := rfl
  have hInt2 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9526922345214555402029 : Int) * (9526922345214555402029 : Int) * (25078154723405459334410359353144696025000000 : Int) = (90762249371748404332707110896549825817316841 : Int) * 5007809373708773605000 * 5007809373708773605000 := rfl
  have hBridge6 : (q11EdgeS001G011082P02U * q11EdgeS001G011082P02U) = N3.frac (90762249371748404332707110896549825817316841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P02U ^ 2) = (q11EdgeS001G011082P02U * q11EdgeS001G011082P02U) := pow_two q11EdgeS001G011082P02U
  have hBridge8 : (q11EdgeS001G011082P02U ^ 2) = N3.frac (90762249371748404332707110896549825817316841) (25078154723405459334410359353144696025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90762249371748404332707110896549825817316841 : Int) * 1003126188936218373376414374125787841 + (8190627333235932396100000000000000 : Int) * 25078154723405459334410359353144696025000000) * (25078154723405459334410359353144696025000000 : Int) = (90967015055079302642609610896549825817316841 : Int) * 25078154723405459334410359353144696025000000 * 1003126188936218373376414374125787841 := rfl
  have hBridge21 : ((q11EdgeS001G011082P02U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = N3.frac (90967015055079302642609610896549825817316841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G011082P02LogArgument = N3.frac (90967015055079302642609610896549825817316841) (25078154723405459334410359353144696025000000) := rfl
  have hInt23 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90967015055079302642609610896549825817316841 : Int) * 25078154723405459334410359353144696025000000 = (90967015055079302642609610896549825817316841 : Int) * 25078154723405459334410359353144696025000000 := rfl
  have hBridge26 : ((q11EdgeS001G011082P02U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = q11EdgeS001G011082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G011082P02AtanArgument_exact : q11EdgeS001G011082P02U / q11EdgeS001G011082Y = q11EdgeS001G011082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G011082P02U = N3.frac (9526922345214555402029) (5007809373708773605000) := rfl
  have hBridge2 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (90502084690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9526922345214555402029 : Int) * 1001561874741754721 * (452510423450000000000 : Int) = (9526922345214555402029 : Int) * 5007809373708773605000 * (90502084690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G011082P02U / q11EdgeS001G011082Y) = N3.frac (9526922345214555402029) (452510423450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G011082P02AtanArgument = N3.frac (9526922345214555402029) (452510423450000000000) := rfl
  have hInt10 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9526922345214555402029 : Int) * 452510423450000000000 = (9526922345214555402029 : Int) * 452510423450000000000 := rfl
  have hBridge13 : (q11EdgeS001G011082P02U / q11EdgeS001G011082Y) = q11EdgeS001G011082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G011082P02LogK : Int := 2
def q11EdgeS001G011082P02LogDown : Rat := ((997075860447 : Rat) / 1099511627776)
def q11EdgeS001G011082P02LogUp : Rat := ((31158620639 : Rat) / 34359738368)
def q11EdgeS001G011082P02LogY : Rat := ((-102435767329 : Rat) / 2096587488223)
theorem q11EdgeS001G011082P02LogK_exact : logRed q11EdgeS001G011082P02LogArgument = q11EdgeS001G011082P02LogK := by
  have hBridge1 : q11EdgeS001G011082P02LogArgument = N3.frac (90967015055079302642609610896549825817316841) (25078154723405459334410359353144696025000000) := rfl
  have hInt2 : (25078154723405459334410359353144696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1087853665040597899849173940703856444724761 : Int) * 90967015055079302642609610896549825817316841 + (-3946016037340775639974851246215038588869671 : Int) * 25078154723405459334410359353144696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G011082P02LogArgument.num = (90967015055079302642609610896549825817316841 : Int) ∧ q11EdgeS001G011082P02LogArgument.den = (25078154723405459334410359353144696025000000 : Nat) := N3.canonical hInt2 (1087853665040597899849173940703856444724761) (-3946016037340775639974851246215038588869671) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90967015055079302642609610896549825817316841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90967015055079302642609610896549825817316841 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90967015055079302642609610896549825817316841 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25078154723405459334410359353144696025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25078154723405459334410359353144696025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25078154723405459334410359353144696025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100312618893621837337641437412578784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90967015055079302642609610896549825817316841 : Int) * 1 * (100312618893621837337641437412578784100000000 : Int) = (90967015055079302642609610896549825817316841 : Int) * 25078154723405459334410359353144696025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G011082P02LogArgument / pow2z (2 : Int)) = N3.frac (90967015055079302642609610896549825817316841) (100312618893621837337641437412578784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100312618893621837337641437412578784100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100312618893621837337641437412578784099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (90967015055079302642609610896549825817316841 : Int) * 3 ≤ (4 : Int) * 100312618893621837337641437412578784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128349430409249441422736916960665658948049477 rfl
  have hBridge42 : (q11EdgeS001G011082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100312618893621837337641437412578784100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100312618893621837337641437412578784099999999 rfl
  have hInt45 : (2 : Int) * 100312618893621837337641437412578784100000000 ≤ (90967015055079302642609610896549825817316841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72275807377994233252545957864491909251950523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G011082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G011082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G011082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90967015055079302642609610896549825817316841 : Int) - (Nat.log2 25078154723405459334410359353144696025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G011082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G011082P02LogDown_exact : rdn (q11EdgeS001G011082P02LogArgument / pow2z q11EdgeS001G011082P02LogK) = q11EdgeS001G011082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G011082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G011082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P02LogArgument = N3.frac (90967015055079302642609610896549825817316841) (25078154723405459334410359353144696025000000) := rfl
  have hInt10 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100312618893621837337641437412578784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90967015055079302642609610896549825817316841 : Int) * 1 * (100312618893621837337641437412578784100000000 : Int) = (90967015055079302642609610896549825817316841 : Int) * 25078154723405459334410359353144696025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P02LogArgument / pow2z q11EdgeS001G011082P02LogK) = N3.frac (90967015055079302642609610896549825817316841) (100312618893621837337641437412578784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100312618893621837337641437412578784100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (997075860447 : Int) * 100312618893621837337641437412578784100000000 ≤ (90967015055079302642609610896549825817316841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84159721684723783658597229002766963948175616 rfl
  have hInt18 : (90967015055079302642609610896549825817316841 : Int) * 1099511627776 < ((997075860447 : Int)+1) * 100312618893621837337641437412578784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16152897208898053679044208409811820151824383 rfl
  have hBridge19 : (rdn (q11EdgeS001G011082P02LogArgument / pow2z q11EdgeS001G011082P02LogK)) = N3.frac (997075860447) 1099511627776 := root129_rdn_cert (997075860447 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082P02LogDown = N3.frac (997075860447) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997075860447 : Int) * 1099511627776 = (997075860447 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G011082P02LogArgument / pow2z q11EdgeS001G011082P02LogK)) = q11EdgeS001G011082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082P02LogUp_exact : rup (q11EdgeS001G011082P02LogArgument / pow2z q11EdgeS001G011082P02LogK) = q11EdgeS001G011082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G011082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G011082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P02LogArgument = N3.frac (90967015055079302642609610896549825817316841) (25078154723405459334410359353144696025000000) := rfl
  have hInt10 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100312618893621837337641437412578784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90967015055079302642609610896549825817316841 : Int) * 1 * (100312618893621837337641437412578784100000000 : Int) = (90967015055079302642609610896549825817316841 : Int) * 25078154723405459334410359353144696025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P02LogArgument / pow2z q11EdgeS001G011082P02LogK) = N3.frac (90967015055079302642609610896549825817316841) (100312618893621837337641437412578784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100312618893621837337641437412578784100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((997075860448 : Int)-1) * 100312618893621837337641437412578784100000000 < (90967015055079302642609610896549825817316841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84159721684723783658597229002766963948175615 rfl
  have hInt18 : (90967015055079302642609610896549825817316841 : Int) * 1099511627776 ≤ (997075860448 : Int) * 100312618893621837337641437412578784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16152897208898053679044208409811820151824384 rfl
  have hBridge19 : (rup (q11EdgeS001G011082P02LogArgument / pow2z q11EdgeS001G011082P02LogK)) = N3.frac (997075860448) 1099511627776 := root129_rup_cert (997075860448 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082P02LogUp = N3.frac (31158620639) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997075860448 : Int) * 34359738368 = (31158620639 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G011082P02LogArgument / pow2z q11EdgeS001G011082P02LogK)) = q11EdgeS001G011082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082P02LogY_exact : logCoordinate q11EdgeS001G011082P02LogDown = q11EdgeS001G011082P02LogY := by
  have hBridge1 : q11EdgeS001G011082P02LogDown = N3.frac (997075860447) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((997075860447 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-102435767329 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G011082P02LogDown - (1 : Rat)) = N3.frac (-102435767329) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((997075860447 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2096587488223 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G011082P02LogDown + (1 : Rat)) = N3.frac (2096587488223) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-102435767329 : Int) * 1099511627776 * (2096587488223 : Int) = (-102435767329 : Int) * 1099511627776 * (2096587488223 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G011082P02LogDown - (1 : Rat)) / (q11EdgeS001G011082P02LogDown + (1 : Rat))) = N3.frac (-102435767329) (2096587488223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G011082P02LogDown = ((q11EdgeS001G011082P02LogDown - (1 : Rat)) / (q11EdgeS001G011082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G011082P02LogDown = N3.frac (-102435767329) (2096587488223) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G011082P02LogY = N3.frac (-102435767329) (2096587488223) := rfl
  have hInt23 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-102435767329 : Int) * 2096587488223 = (-102435767329 : Int) * 2096587488223 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G011082P02LogDown = q11EdgeS001G011082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G011082P02LogH0 : Rat := ((812982182669638853874874841104473672115703528783728875279722841121441179357455408816985525239078090451971298766969513311869236 : Rat) / 812334870517343665359572507332845425443150487091973851331468708610313011866166209297676992615096590908166948113045327722926255)
def q11EdgeS001G011082P02LogH1 : Rat := ((61689394890577596935595572921299646245477000342708787944134260419757271009692186792416002824102755141 : Rat) / 184803042446493412231885625945138147270585696108837561818920156058240943492538074366230453386459898095)
def q11EdgeS001G011082P02LogH2 : Rat := ((8422759342594879194546561475166950174844234621973236579308757132611192479136 : Rat) / 42041977683083203103973243430332135752340677438780672888590681543373462987055)
def q11EdgeS001G011082P02LogH3 : Rat := ((1916435979726158712454978691346577814617212049608815 : Rat) / 13390142336121297129255576618928309292791742471906613)
def q11EdgeS001G011082P02LogH4 : Rat := ((48446907831360039014823188 : Rat) / 435172230481549588206075171)
def q11EdgeS001G011082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082P02LogP1 : Rat := ((10493086428281023794241 : Rat) / 4395679095773228163697729)
def q11EdgeS001G011082P02LogP2 : Rat := ((110104862791375413106669577695225607904766081 : Rat) / 19321994713017744775260572321685871995370479757441)
def q11EdgeS001G011082P02LogP3 : Rat := ((1155339841443925629028504882996538432690547925299751794270179939521 : Rat) / 84933288248652935563582309960266940913819550381375096744627639481562551489)
def q11EdgeS001G011082P02LogP4 : Rat := ((12123080810307605926880734733214118452008662954870060552410060174987019531073995328098561 : Rat) / 373339479689885681276536618070986156102193325472399114785697284966143320186945604780263542194868481)
def q11EdgeS001G011082P02LogP5 : Rat := ((127208534719592856423727498203670310835370137042626892817411108078391295264957445272552804244259473292232187201 : Rat) / 1641080546499684172443580822894637223117475731498937073396906482041036387608416584439751500232518365471044339622313793379649)
def q11EdgeS001G011082P02LogP6 : Rat := ((1334810149227675212512305596086242369978605669901687876707530332447062160436995281245801469806674773537896367071459701067571217709441 : Rat) / 7213663452728766838362639651508257588050074688679709936363800035156084615420167045687740153181684950050487054598557988128528612042499938595776117121)
theorem q11EdgeS001G011082P02LogH6_exact : hsum (q11EdgeS001G011082P02LogY ^ 2) 6 0 = q11EdgeS001G011082P02LogH6 := by
  have hBridge1 : q11EdgeS001G011082P02LogY = N3.frac (-102435767329) (2096587488223) := rfl
  have hInt2 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102435767329 : Int) * (-102435767329 : Int) * (4395679095773228163697729 : Int) = (10493086428281023794241 : Int) * 2096587488223 * 2096587488223 := rfl
  have hBridge6 : (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) = N3.frac (10493086428281023794241) (4395679095773228163697729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P02LogY ^ 2) = (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) := pow_two q11EdgeS001G011082P02LogY
  have hBridge8 : (q11EdgeS001G011082P02LogY ^ 2) = N3.frac (10493086428281023794241) (4395679095773228163697729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G011082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G011082P02LogH5_exact : hsum (q11EdgeS001G011082P02LogY ^ 2) 5 1 = q11EdgeS001G011082P02LogH5 := by
  have hBridge1 : q11EdgeS001G011082P02LogY = N3.frac (-102435767329) (2096587488223) := rfl
  have hInt2 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102435767329 : Int) * (-102435767329 : Int) * (4395679095773228163697729 : Int) = (10493086428281023794241 : Int) * 2096587488223 * 2096587488223 := rfl
  have hBridge6 : (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) = N3.frac (10493086428281023794241) (4395679095773228163697729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P02LogY ^ 2) = (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) := pow_two q11EdgeS001G011082P02LogY
  have hBridge8 : (q11EdgeS001G011082P02LogY ^ 2) = N3.frac (10493086428281023794241) (4395679095773228163697729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10493086428281023794241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4395679095773228163697729 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G011082P02LogY ^ 2) * q11EdgeS001G011082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082P02LogY ^ 2) * q11EdgeS001G011082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082P02LogY ^ 2) * q11EdgeS001G011082P02LogH6)) = q11EdgeS001G011082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P02LogY ^ 2) 5 0 q11EdgeS001G011082P02LogH6 q11EdgeS001G011082P02LogH5 q11EdgeS001G011082P02LogH6_exact hBridge32
theorem q11EdgeS001G011082P02LogH4_exact : hsum (q11EdgeS001G011082P02LogY ^ 2) 4 2 = q11EdgeS001G011082P02LogH4 := by
  have hBridge1 : q11EdgeS001G011082P02LogY = N3.frac (-102435767329) (2096587488223) := rfl
  have hInt2 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102435767329 : Int) * (-102435767329 : Int) * (4395679095773228163697729 : Int) = (10493086428281023794241 : Int) * 2096587488223 * 2096587488223 := rfl
  have hBridge6 : (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) = N3.frac (10493086428281023794241) (4395679095773228163697729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P02LogY ^ 2) = (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) := pow_two q11EdgeS001G011082P02LogY
  have hBridge8 : (q11EdgeS001G011082P02LogY ^ 2) = N3.frac (10493086428281023794241) (4395679095773228163697729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P02LogH4 = N3.frac (48446907831360039014823188) (435172230481549588206075171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48352470053505509800675019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10493086428281023794241 : Int) * (1 : Int) * (48352470053505509800675019 : Int) = (10493086428281023794241 : Int) * 4395679095773228163697729 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G011082P02LogY ^ 2) * q11EdgeS001G011082P02LogH5) = N3.frac (10493086428281023794241) (48352470053505509800675019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48352470053505509800675019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435172230481549588206075171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48352470053505509800675019 + (10493086428281023794241 : Int) * 9) * (435172230481549588206075171 : Int) = (48446907831360039014823188 : Int) * 9 * 48352470053505509800675019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082P02LogY ^ 2) * q11EdgeS001G011082P02LogH5)) = N3.frac (48446907831360039014823188) (435172230481549588206075171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435172230481549588206075171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435172230481549588206075171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48446907831360039014823188 : Int) * 435172230481549588206075171 = (48446907831360039014823188 : Int) * 435172230481549588206075171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082P02LogY ^ 2) * q11EdgeS001G011082P02LogH5)) = q11EdgeS001G011082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P02LogY ^ 2) 4 1 q11EdgeS001G011082P02LogH5 q11EdgeS001G011082P02LogH4 q11EdgeS001G011082P02LogH5_exact hBridge32
theorem q11EdgeS001G011082P02LogH3_exact : hsum (q11EdgeS001G011082P02LogY ^ 2) 3 3 = q11EdgeS001G011082P02LogH3 := by
  have hBridge1 : q11EdgeS001G011082P02LogY = N3.frac (-102435767329) (2096587488223) := rfl
  have hInt2 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102435767329 : Int) * (-102435767329 : Int) * (4395679095773228163697729 : Int) = (10493086428281023794241 : Int) * 2096587488223 * 2096587488223 := rfl
  have hBridge6 : (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) = N3.frac (10493086428281023794241) (4395679095773228163697729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P02LogY ^ 2) = (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) := pow_two q11EdgeS001G011082P02LogY
  have hBridge8 : (q11EdgeS001G011082P02LogY ^ 2) = N3.frac (10493086428281023794241) (4395679095773228163697729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P02LogH3 = N3.frac (1916435979726158712454978691346577814617212049608815) (13390142336121297129255576618928309292791742471906613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P02LogH4 = N3.frac (48446907831360039014823188) (435172230481549588206075171) := rfl
  have hInt19 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435172230481549588206075171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1912877476588756732750796659846901327541677495986659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10493086428281023794241 : Int) * (48446907831360039014823188 : Int) * (1912877476588756732750796659846901327541677495986659 : Int) = (508357591057425672026004499953783867933507660308 : Int) * 4395679095773228163697729 * 435172230481549588206075171 := rfl
  have hBridge23 : ((q11EdgeS001G011082P02LogY ^ 2) * q11EdgeS001G011082P02LogH4) = N3.frac (508357591057425672026004499953783867933507660308) (1912877476588756732750796659846901327541677495986659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1912877476588756732750796659846901327541677495986659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13390142336121297129255576618928309292791742471906613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1912877476588756732750796659846901327541677495986659 + (508357591057425672026004499953783867933507660308 : Int) * 7) * (13390142336121297129255576618928309292791742471906613 : Int) = (1916435979726158712454978691346577814617212049608815 : Int) * 7 * 1912877476588756732750796659846901327541677495986659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082P02LogY ^ 2) * q11EdgeS001G011082P02LogH4)) = N3.frac (1916435979726158712454978691346577814617212049608815) (13390142336121297129255576618928309292791742471906613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13390142336121297129255576618928309292791742471906613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13390142336121297129255576618928309292791742471906613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1916435979726158712454978691346577814617212049608815 : Int) * 13390142336121297129255576618928309292791742471906613 = (1916435979726158712454978691346577814617212049608815 : Int) * 13390142336121297129255576618928309292791742471906613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082P02LogY ^ 2) * q11EdgeS001G011082P02LogH4)) = q11EdgeS001G011082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P02LogY ^ 2) 3 2 q11EdgeS001G011082P02LogH4 q11EdgeS001G011082P02LogH3 q11EdgeS001G011082P02LogH4_exact hBridge32
theorem q11EdgeS001G011082P02LogH2_exact : hsum (q11EdgeS001G011082P02LogY ^ 2) 2 4 = q11EdgeS001G011082P02LogH2 := by
  have hBridge1 : q11EdgeS001G011082P02LogY = N3.frac (-102435767329) (2096587488223) := rfl
  have hInt2 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102435767329 : Int) * (-102435767329 : Int) * (4395679095773228163697729 : Int) = (10493086428281023794241 : Int) * 2096587488223 * 2096587488223 := rfl
  have hBridge6 : (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) = N3.frac (10493086428281023794241) (4395679095773228163697729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P02LogY ^ 2) = (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) := pow_two q11EdgeS001G011082P02LogY
  have hBridge8 : (q11EdgeS001G011082P02LogY ^ 2) = N3.frac (10493086428281023794241) (4395679095773228163697729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P02LogH2 = N3.frac (8422759342594879194546561475166950174844234621973236579308757132611192479136) (42041977683083203103973243430332135752340677438780672888590681543373462987055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P02LogH3 = N3.frac (1916435979726158712454978691346577814617212049608815) (13390142336121297129255576618928309292791742471906613) := rfl
  have hInt19 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13390142336121297129255576618928309292791742471906613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8408395536616640620794648686066427150468135487756134577718136308674692597411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10493086428281023794241 : Int) * (1916435979726158712454978691346577814617212049608815 : Int) * (8408395536616640620794648686066427150468135487756134577718136308674692597411 : Int) = (2872761195647714750382557820104604875219826843420400318124164787299976345 : Int) * 4395679095773228163697729 * 13390142336121297129255576618928309292791742471906613 := rfl
  have hBridge23 : ((q11EdgeS001G011082P02LogY ^ 2) * q11EdgeS001G011082P02LogH3) = N3.frac (2872761195647714750382557820104604875219826843420400318124164787299976345) (8408395536616640620794648686066427150468135487756134577718136308674692597411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8408395536616640620794648686066427150468135487756134577718136308674692597411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42041977683083203103973243430332135752340677438780672888590681543373462987055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8408395536616640620794648686066427150468135487756134577718136308674692597411 + (2872761195647714750382557820104604875219826843420400318124164787299976345 : Int) * 5) * (42041977683083203103973243430332135752340677438780672888590681543373462987055 : Int) = (8422759342594879194546561475166950174844234621973236579308757132611192479136 : Int) * 5 * 8408395536616640620794648686066427150468135487756134577718136308674692597411 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082P02LogY ^ 2) * q11EdgeS001G011082P02LogH3)) = N3.frac (8422759342594879194546561475166950174844234621973236579308757132611192479136) (42041977683083203103973243430332135752340677438780672888590681543373462987055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42041977683083203103973243430332135752340677438780672888590681543373462987055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42041977683083203103973243430332135752340677438780672888590681543373462987055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8422759342594879194546561475166950174844234621973236579308757132611192479136 : Int) * 42041977683083203103973243430332135752340677438780672888590681543373462987055 = (8422759342594879194546561475166950174844234621973236579308757132611192479136 : Int) * 42041977683083203103973243430332135752340677438780672888590681543373462987055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082P02LogY ^ 2) * q11EdgeS001G011082P02LogH3)) = q11EdgeS001G011082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P02LogY ^ 2) 2 3 q11EdgeS001G011082P02LogH3 q11EdgeS001G011082P02LogH2 q11EdgeS001G011082P02LogH3_exact hBridge32
theorem q11EdgeS001G011082P02LogH1_exact : hsum (q11EdgeS001G011082P02LogY ^ 2) 1 5 = q11EdgeS001G011082P02LogH1 := by
  have hBridge1 : q11EdgeS001G011082P02LogY = N3.frac (-102435767329) (2096587488223) := rfl
  have hInt2 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102435767329 : Int) * (-102435767329 : Int) * (4395679095773228163697729 : Int) = (10493086428281023794241 : Int) * 2096587488223 * 2096587488223 := rfl
  have hBridge6 : (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) = N3.frac (10493086428281023794241) (4395679095773228163697729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P02LogY ^ 2) = (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) := pow_two q11EdgeS001G011082P02LogY
  have hBridge8 : (q11EdgeS001G011082P02LogY ^ 2) = N3.frac (10493086428281023794241) (4395679095773228163697729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P02LogH1 = N3.frac (61689394890577596935595572921299646245477000342708787944134260419757271009692186792416002824102755141) (184803042446493412231885625945138147270585696108837561818920156058240943492538074366230453386459898095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P02LogH2 = N3.frac (8422759342594879194546561475166950174844234621973236579308757132611192479136) (42041977683083203103973243430332135752340677438780672888590681543373462987055) := rfl
  have hInt19 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42041977683083203103973243430332135752340677438780672888590681543373462987055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (184803042446493412231885625945138147270585696108837561818920156058240943492538074366230453386459898095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10493086428281023794241 : Int) * (8422759342594879194546561475166950174844234621973236579308757132611192479136 : Int) * (184803042446493412231885625945138147270585696108837561818920156058240943492538074366230453386459898095 : Int) = (88380741746459524967030939586930488615101639762934004494208400343623178846162003672518361949455776 : Int) * 4395679095773228163697729 * 42041977683083203103973243430332135752340677438780672888590681543373462987055 := rfl
  have hBridge23 : ((q11EdgeS001G011082P02LogY ^ 2) * q11EdgeS001G011082P02LogH2) = N3.frac (88380741746459524967030939586930488615101639762934004494208400343623178846162003672518361949455776) (184803042446493412231885625945138147270585696108837561818920156058240943492538074366230453386459898095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (184803042446493412231885625945138147270585696108837561818920156058240943492538074366230453386459898095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (184803042446493412231885625945138147270585696108837561818920156058240943492538074366230453386459898095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 184803042446493412231885625945138147270585696108837561818920156058240943492538074366230453386459898095 + (88380741746459524967030939586930488615101639762934004494208400343623178846162003672518361949455776 : Int) * 3) * (184803042446493412231885625945138147270585696108837561818920156058240943492538074366230453386459898095 : Int) = (61689394890577596935595572921299646245477000342708787944134260419757271009692186792416002824102755141 : Int) * 3 * 184803042446493412231885625945138147270585696108837561818920156058240943492538074366230453386459898095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082P02LogY ^ 2) * q11EdgeS001G011082P02LogH2)) = N3.frac (61689394890577596935595572921299646245477000342708787944134260419757271009692186792416002824102755141) (184803042446493412231885625945138147270585696108837561818920156058240943492538074366230453386459898095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (184803042446493412231885625945138147270585696108837561818920156058240943492538074366230453386459898095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (184803042446493412231885625945138147270585696108837561818920156058240943492538074366230453386459898095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61689394890577596935595572921299646245477000342708787944134260419757271009692186792416002824102755141 : Int) * 184803042446493412231885625945138147270585696108837561818920156058240943492538074366230453386459898095 = (61689394890577596935595572921299646245477000342708787944134260419757271009692186792416002824102755141 : Int) * 184803042446493412231885625945138147270585696108837561818920156058240943492538074366230453386459898095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082P02LogY ^ 2) * q11EdgeS001G011082P02LogH2)) = q11EdgeS001G011082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P02LogY ^ 2) 1 4 q11EdgeS001G011082P02LogH2 q11EdgeS001G011082P02LogH1 q11EdgeS001G011082P02LogH2_exact hBridge32
theorem q11EdgeS001G011082P02LogH0_exact : hsum (q11EdgeS001G011082P02LogY ^ 2) 0 6 = q11EdgeS001G011082P02LogH0 := by
  have hBridge1 : q11EdgeS001G011082P02LogY = N3.frac (-102435767329) (2096587488223) := rfl
  have hInt2 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102435767329 : Int) * (-102435767329 : Int) * (4395679095773228163697729 : Int) = (10493086428281023794241 : Int) * 2096587488223 * 2096587488223 := rfl
  have hBridge6 : (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) = N3.frac (10493086428281023794241) (4395679095773228163697729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P02LogY ^ 2) = (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) := pow_two q11EdgeS001G011082P02LogY
  have hBridge8 : (q11EdgeS001G011082P02LogY ^ 2) = N3.frac (10493086428281023794241) (4395679095773228163697729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P02LogH0 = N3.frac (812982182669638853874874841104473672115703528783728875279722841121441179357455408816985525239078090451971298766969513311869236) (812334870517343665359572507332845425443150487091973851331468708610313011866166209297676992615096590908166948113045327722926255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P02LogH1 = N3.frac (61689394890577596935595572921299646245477000342708787944134260419757271009692186792416002824102755141) (184803042446493412231885625945138147270585696108837561818920156058240943492538074366230453386459898095) := rfl
  have hInt19 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (184803042446493412231885625945138147270585696108837561818920156058240943492538074366230453386459898095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (812334870517343665359572507332845425443150487091973851331468708610313011866166209297676992615096590908166948113045327722926255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10493086428281023794241 : Int) * (61689394890577596935595572921299646245477000342708787944134260419757271009692186792416002824102755141 : Int) * (812334870517343665359572507332845425443150487091973851331468708610313011866166209297676992615096590908166948113045327722926255 : Int) = (647312152295188515302333771628246672553041691755023948254132511128167491289199519308532623981499543804350653924185588942981 : Int) * 4395679095773228163697729 * 184803042446493412231885625945138147270585696108837561818920156058240943492538074366230453386459898095 := rfl
  have hBridge23 : ((q11EdgeS001G011082P02LogY ^ 2) * q11EdgeS001G011082P02LogH1) = N3.frac (647312152295188515302333771628246672553041691755023948254132511128167491289199519308532623981499543804350653924185588942981) (812334870517343665359572507332845425443150487091973851331468708610313011866166209297676992615096590908166948113045327722926255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (812334870517343665359572507332845425443150487091973851331468708610313011866166209297676992615096590908166948113045327722926255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (812334870517343665359572507332845425443150487091973851331468708610313011866166209297676992615096590908166948113045327722926255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 812334870517343665359572507332845425443150487091973851331468708610313011866166209297676992615096590908166948113045327722926255 + (647312152295188515302333771628246672553041691755023948254132511128167491289199519308532623981499543804350653924185588942981 : Int) * 1) * (812334870517343665359572507332845425443150487091973851331468708610313011866166209297676992615096590908166948113045327722926255 : Int) = (812982182669638853874874841104473672115703528783728875279722841121441179357455408816985525239078090451971298766969513311869236 : Int) * 1 * 812334870517343665359572507332845425443150487091973851331468708610313011866166209297676992615096590908166948113045327722926255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082P02LogY ^ 2) * q11EdgeS001G011082P02LogH1)) = N3.frac (812982182669638853874874841104473672115703528783728875279722841121441179357455408816985525239078090451971298766969513311869236) (812334870517343665359572507332845425443150487091973851331468708610313011866166209297676992615096590908166948113045327722926255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (812334870517343665359572507332845425443150487091973851331468708610313011866166209297676992615096590908166948113045327722926255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (812334870517343665359572507332845425443150487091973851331468708610313011866166209297676992615096590908166948113045327722926255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (812982182669638853874874841104473672115703528783728875279722841121441179357455408816985525239078090451971298766969513311869236 : Int) * 812334870517343665359572507332845425443150487091973851331468708610313011866166209297676992615096590908166948113045327722926255 = (812982182669638853874874841104473672115703528783728875279722841121441179357455408816985525239078090451971298766969513311869236 : Int) * 812334870517343665359572507332845425443150487091973851331468708610313011866166209297676992615096590908166948113045327722926255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082P02LogY ^ 2) * q11EdgeS001G011082P02LogH1)) = q11EdgeS001G011082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P02LogY ^ 2) 0 5 q11EdgeS001G011082P02LogH1 q11EdgeS001G011082P02LogH0 q11EdgeS001G011082P02LogH1_exact hBridge32
theorem q11EdgeS001G011082P02LogP0_exact : (q11EdgeS001G011082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G011082P02LogP0 := by
  have hBridge1 : q11EdgeS001G011082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G011082P02LogP1_exact : (q11EdgeS001G011082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G011082P02LogP1 := by
  have hBridge1 : q11EdgeS001G011082P02LogP1 = N3.frac (10493086428281023794241) (4395679095773228163697729) := rfl
  have hBridge2 : q11EdgeS001G011082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082P02LogY = N3.frac (-102435767329) (2096587488223) := rfl
  have hInt4 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102435767329 : Int) * (-102435767329 : Int) * (4395679095773228163697729 : Int) = (10493086428281023794241 : Int) * 2096587488223 * 2096587488223 := rfl
  have hBridge8 : (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) = N3.frac (10493086428281023794241) (4395679095773228163697729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P02LogY ^ 2) = (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) := pow_two q11EdgeS001G011082P02LogY
  have hBridge10 : (q11EdgeS001G011082P02LogY ^ 2) = N3.frac (10493086428281023794241) (4395679095773228163697729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10493086428281023794241 : Int) * (4395679095773228163697729 : Int) = (10493086428281023794241 : Int) * 1 * 4395679095773228163697729 := rfl
  have hBridge15 : (q11EdgeS001G011082P02LogP0 * (q11EdgeS001G011082P02LogY ^ 2)) = N3.frac (10493086428281023794241) (4395679095773228163697729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10493086428281023794241 : Int) * 4395679095773228163697729 = (10493086428281023794241 : Int) * 4395679095773228163697729 := rfl
  have hBridge19 : (q11EdgeS001G011082P02LogP0 * (q11EdgeS001G011082P02LogY ^ 2)) = q11EdgeS001G011082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P02LogY ^ 2) 0 q11EdgeS001G011082P02LogP0 q11EdgeS001G011082P02LogP1 q11EdgeS001G011082P02LogP0_exact hBridge19
theorem q11EdgeS001G011082P02LogP2_exact : (q11EdgeS001G011082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G011082P02LogP2 := by
  have hBridge1 : q11EdgeS001G011082P02LogP2 = N3.frac (110104862791375413106669577695225607904766081) (19321994713017744775260572321685871995370479757441) := rfl
  have hBridge2 : q11EdgeS001G011082P02LogP1 = N3.frac (10493086428281023794241) (4395679095773228163697729) := rfl
  have hBridge3 : q11EdgeS001G011082P02LogY = N3.frac (-102435767329) (2096587488223) := rfl
  have hInt4 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102435767329 : Int) * (-102435767329 : Int) * (4395679095773228163697729 : Int) = (10493086428281023794241 : Int) * 2096587488223 * 2096587488223 := rfl
  have hBridge8 : (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) = N3.frac (10493086428281023794241) (4395679095773228163697729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P02LogY ^ 2) = (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) := pow_two q11EdgeS001G011082P02LogY
  have hBridge10 : (q11EdgeS001G011082P02LogY ^ 2) = N3.frac (10493086428281023794241) (4395679095773228163697729) := hBridge9.trans hBridge8
  have hInt11 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19321994713017744775260572321685871995370479757441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10493086428281023794241 : Int) * (10493086428281023794241 : Int) * (19321994713017744775260572321685871995370479757441 : Int) = (110104862791375413106669577695225607904766081 : Int) * 4395679095773228163697729 * 4395679095773228163697729 := rfl
  have hBridge15 : (q11EdgeS001G011082P02LogP1 * (q11EdgeS001G011082P02LogY ^ 2)) = N3.frac (110104862791375413106669577695225607904766081) (19321994713017744775260572321685871995370479757441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19321994713017744775260572321685871995370479757441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19321994713017744775260572321685871995370479757441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (110104862791375413106669577695225607904766081 : Int) * 19321994713017744775260572321685871995370479757441 = (110104862791375413106669577695225607904766081 : Int) * 19321994713017744775260572321685871995370479757441 := rfl
  have hBridge19 : (q11EdgeS001G011082P02LogP1 * (q11EdgeS001G011082P02LogY ^ 2)) = q11EdgeS001G011082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P02LogY ^ 2) 1 q11EdgeS001G011082P02LogP1 q11EdgeS001G011082P02LogP2 q11EdgeS001G011082P02LogP1_exact hBridge19
theorem q11EdgeS001G011082P02LogP3_exact : (q11EdgeS001G011082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G011082P02LogP3 := by
  have hBridge1 : q11EdgeS001G011082P02LogP3 = N3.frac (1155339841443925629028504882996538432690547925299751794270179939521) (84933288248652935563582309960266940913819550381375096744627639481562551489) := rfl
  have hBridge2 : q11EdgeS001G011082P02LogP2 = N3.frac (110104862791375413106669577695225607904766081) (19321994713017744775260572321685871995370479757441) := rfl
  have hBridge3 : q11EdgeS001G011082P02LogY = N3.frac (-102435767329) (2096587488223) := rfl
  have hInt4 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102435767329 : Int) * (-102435767329 : Int) * (4395679095773228163697729 : Int) = (10493086428281023794241 : Int) * 2096587488223 * 2096587488223 := rfl
  have hBridge8 : (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) = N3.frac (10493086428281023794241) (4395679095773228163697729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P02LogY ^ 2) = (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) := pow_two q11EdgeS001G011082P02LogY
  have hBridge10 : (q11EdgeS001G011082P02LogY ^ 2) = N3.frac (10493086428281023794241) (4395679095773228163697729) := hBridge9.trans hBridge8
  have hInt11 : (19321994713017744775260572321685871995370479757441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84933288248652935563582309960266940913819550381375096744627639481562551489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110104862791375413106669577695225607904766081 : Int) * (10493086428281023794241 : Int) * (84933288248652935563582309960266940913819550381375096744627639481562551489 : Int) = (1155339841443925629028504882996538432690547925299751794270179939521 : Int) * 19321994713017744775260572321685871995370479757441 * 4395679095773228163697729 := rfl
  have hBridge15 : (q11EdgeS001G011082P02LogP2 * (q11EdgeS001G011082P02LogY ^ 2)) = N3.frac (1155339841443925629028504882996538432690547925299751794270179939521) (84933288248652935563582309960266940913819550381375096744627639481562551489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84933288248652935563582309960266940913819550381375096744627639481562551489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84933288248652935563582309960266940913819550381375096744627639481562551489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1155339841443925629028504882996538432690547925299751794270179939521 : Int) * 84933288248652935563582309960266940913819550381375096744627639481562551489 = (1155339841443925629028504882996538432690547925299751794270179939521 : Int) * 84933288248652935563582309960266940913819550381375096744627639481562551489 := rfl
  have hBridge19 : (q11EdgeS001G011082P02LogP2 * (q11EdgeS001G011082P02LogY ^ 2)) = q11EdgeS001G011082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P02LogY ^ 2) 2 q11EdgeS001G011082P02LogP2 q11EdgeS001G011082P02LogP3 q11EdgeS001G011082P02LogP2_exact hBridge19
theorem q11EdgeS001G011082P02LogP4_exact : (q11EdgeS001G011082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G011082P02LogP4 := by
  have hBridge1 : q11EdgeS001G011082P02LogP4 = N3.frac (12123080810307605926880734733214118452008662954870060552410060174987019531073995328098561) (373339479689885681276536618070986156102193325472399114785697284966143320186945604780263542194868481) := rfl
  have hBridge2 : q11EdgeS001G011082P02LogP3 = N3.frac (1155339841443925629028504882996538432690547925299751794270179939521) (84933288248652935563582309960266940913819550381375096744627639481562551489) := rfl
  have hBridge3 : q11EdgeS001G011082P02LogY = N3.frac (-102435767329) (2096587488223) := rfl
  have hInt4 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102435767329 : Int) * (-102435767329 : Int) * (4395679095773228163697729 : Int) = (10493086428281023794241 : Int) * 2096587488223 * 2096587488223 := rfl
  have hBridge8 : (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) = N3.frac (10493086428281023794241) (4395679095773228163697729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P02LogY ^ 2) = (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) := pow_two q11EdgeS001G011082P02LogY
  have hBridge10 : (q11EdgeS001G011082P02LogY ^ 2) = N3.frac (10493086428281023794241) (4395679095773228163697729) := hBridge9.trans hBridge8
  have hInt11 : (84933288248652935563582309960266940913819550381375096744627639481562551489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (373339479689885681276536618070986156102193325472399114785697284966143320186945604780263542194868481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1155339841443925629028504882996538432690547925299751794270179939521 : Int) * (10493086428281023794241 : Int) * (373339479689885681276536618070986156102193325472399114785697284966143320186945604780263542194868481 : Int) = (12123080810307605926880734733214118452008662954870060552410060174987019531073995328098561 : Int) * 84933288248652935563582309960266940913819550381375096744627639481562551489 * 4395679095773228163697729 := rfl
  have hBridge15 : (q11EdgeS001G011082P02LogP3 * (q11EdgeS001G011082P02LogY ^ 2)) = N3.frac (12123080810307605926880734733214118452008662954870060552410060174987019531073995328098561) (373339479689885681276536618070986156102193325472399114785697284966143320186945604780263542194868481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (373339479689885681276536618070986156102193325472399114785697284966143320186945604780263542194868481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (373339479689885681276536618070986156102193325472399114785697284966143320186945604780263542194868481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12123080810307605926880734733214118452008662954870060552410060174987019531073995328098561 : Int) * 373339479689885681276536618070986156102193325472399114785697284966143320186945604780263542194868481 = (12123080810307605926880734733214118452008662954870060552410060174987019531073995328098561 : Int) * 373339479689885681276536618070986156102193325472399114785697284966143320186945604780263542194868481 := rfl
  have hBridge19 : (q11EdgeS001G011082P02LogP3 * (q11EdgeS001G011082P02LogY ^ 2)) = q11EdgeS001G011082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P02LogY ^ 2) 3 q11EdgeS001G011082P02LogP3 q11EdgeS001G011082P02LogP4 q11EdgeS001G011082P02LogP3_exact hBridge19
theorem q11EdgeS001G011082P02LogP5_exact : (q11EdgeS001G011082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G011082P02LogP5 := by
  have hBridge1 : q11EdgeS001G011082P02LogP5 = N3.frac (127208534719592856423727498203670310835370137042626892817411108078391295264957445272552804244259473292232187201) (1641080546499684172443580822894637223117475731498937073396906482041036387608416584439751500232518365471044339622313793379649) := rfl
  have hBridge2 : q11EdgeS001G011082P02LogP4 = N3.frac (12123080810307605926880734733214118452008662954870060552410060174987019531073995328098561) (373339479689885681276536618070986156102193325472399114785697284966143320186945604780263542194868481) := rfl
  have hBridge3 : q11EdgeS001G011082P02LogY = N3.frac (-102435767329) (2096587488223) := rfl
  have hInt4 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102435767329 : Int) * (-102435767329 : Int) * (4395679095773228163697729 : Int) = (10493086428281023794241 : Int) * 2096587488223 * 2096587488223 := rfl
  have hBridge8 : (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) = N3.frac (10493086428281023794241) (4395679095773228163697729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P02LogY ^ 2) = (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) := pow_two q11EdgeS001G011082P02LogY
  have hBridge10 : (q11EdgeS001G011082P02LogY ^ 2) = N3.frac (10493086428281023794241) (4395679095773228163697729) := hBridge9.trans hBridge8
  have hInt11 : (373339479689885681276536618070986156102193325472399114785697284966143320186945604780263542194868481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1641080546499684172443580822894637223117475731498937073396906482041036387608416584439751500232518365471044339622313793379649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12123080810307605926880734733214118452008662954870060552410060174987019531073995328098561 : Int) * (10493086428281023794241 : Int) * (1641080546499684172443580822894637223117475731498937073396906482041036387608416584439751500232518365471044339622313793379649 : Int) = (127208534719592856423727498203670310835370137042626892817411108078391295264957445272552804244259473292232187201 : Int) * 373339479689885681276536618070986156102193325472399114785697284966143320186945604780263542194868481 * 4395679095773228163697729 := rfl
  have hBridge15 : (q11EdgeS001G011082P02LogP4 * (q11EdgeS001G011082P02LogY ^ 2)) = N3.frac (127208534719592856423727498203670310835370137042626892817411108078391295264957445272552804244259473292232187201) (1641080546499684172443580822894637223117475731498937073396906482041036387608416584439751500232518365471044339622313793379649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1641080546499684172443580822894637223117475731498937073396906482041036387608416584439751500232518365471044339622313793379649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1641080546499684172443580822894637223117475731498937073396906482041036387608416584439751500232518365471044339622313793379649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127208534719592856423727498203670310835370137042626892817411108078391295264957445272552804244259473292232187201 : Int) * 1641080546499684172443580822894637223117475731498937073396906482041036387608416584439751500232518365471044339622313793379649 = (127208534719592856423727498203670310835370137042626892817411108078391295264957445272552804244259473292232187201 : Int) * 1641080546499684172443580822894637223117475731498937073396906482041036387608416584439751500232518365471044339622313793379649 := rfl
  have hBridge19 : (q11EdgeS001G011082P02LogP4 * (q11EdgeS001G011082P02LogY ^ 2)) = q11EdgeS001G011082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P02LogY ^ 2) 4 q11EdgeS001G011082P02LogP4 q11EdgeS001G011082P02LogP5 q11EdgeS001G011082P02LogP4_exact hBridge19
theorem q11EdgeS001G011082P02LogP6_exact : (q11EdgeS001G011082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G011082P02LogP6 := by
  have hBridge1 : q11EdgeS001G011082P02LogP6 = N3.frac (1334810149227675212512305596086242369978605669901687876707530332447062160436995281245801469806674773537896367071459701067571217709441) (7213663452728766838362639651508257588050074688679709936363800035156084615420167045687740153181684950050487054598557988128528612042499938595776117121) := rfl
  have hBridge2 : q11EdgeS001G011082P02LogP5 = N3.frac (127208534719592856423727498203670310835370137042626892817411108078391295264957445272552804244259473292232187201) (1641080546499684172443580822894637223117475731498937073396906482041036387608416584439751500232518365471044339622313793379649) := rfl
  have hBridge3 : q11EdgeS001G011082P02LogY = N3.frac (-102435767329) (2096587488223) := rfl
  have hInt4 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102435767329 : Int) * (-102435767329 : Int) * (4395679095773228163697729 : Int) = (10493086428281023794241 : Int) * 2096587488223 * 2096587488223 := rfl
  have hBridge8 : (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) = N3.frac (10493086428281023794241) (4395679095773228163697729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P02LogY ^ 2) = (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) := pow_two q11EdgeS001G011082P02LogY
  have hBridge10 : (q11EdgeS001G011082P02LogY ^ 2) = N3.frac (10493086428281023794241) (4395679095773228163697729) := hBridge9.trans hBridge8
  have hInt11 : (1641080546499684172443580822894637223117475731498937073396906482041036387608416584439751500232518365471044339622313793379649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7213663452728766838362639651508257588050074688679709936363800035156084615420167045687740153181684950050487054598557988128528612042499938595776117121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127208534719592856423727498203670310835370137042626892817411108078391295264957445272552804244259473292232187201 : Int) * (10493086428281023794241 : Int) * (7213663452728766838362639651508257588050074688679709936363800035156084615420167045687740153181684950050487054598557988128528612042499938595776117121 : Int) = (1334810149227675212512305596086242369978605669901687876707530332447062160436995281245801469806674773537896367071459701067571217709441 : Int) * 1641080546499684172443580822894637223117475731498937073396906482041036387608416584439751500232518365471044339622313793379649 * 4395679095773228163697729 := rfl
  have hBridge15 : (q11EdgeS001G011082P02LogP5 * (q11EdgeS001G011082P02LogY ^ 2)) = N3.frac (1334810149227675212512305596086242369978605669901687876707530332447062160436995281245801469806674773537896367071459701067571217709441) (7213663452728766838362639651508257588050074688679709936363800035156084615420167045687740153181684950050487054598557988128528612042499938595776117121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7213663452728766838362639651508257588050074688679709936363800035156084615420167045687740153181684950050487054598557988128528612042499938595776117121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7213663452728766838362639651508257588050074688679709936363800035156084615420167045687740153181684950050487054598557988128528612042499938595776117121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1334810149227675212512305596086242369978605669901687876707530332447062160436995281245801469806674773537896367071459701067571217709441 : Int) * 7213663452728766838362639651508257588050074688679709936363800035156084615420167045687740153181684950050487054598557988128528612042499938595776117121 = (1334810149227675212512305596086242369978605669901687876707530332447062160436995281245801469806674773537896367071459701067571217709441 : Int) * 7213663452728766838362639651508257588050074688679709936363800035156084615420167045687740153181684950050487054598557988128528612042499938595776117121 := rfl
  have hBridge19 : (q11EdgeS001G011082P02LogP5 * (q11EdgeS001G011082P02LogY ^ 2)) = q11EdgeS001G011082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P02LogY ^ 2) 5 q11EdgeS001G011082P02LogP5 q11EdgeS001G011082P02LogP6 q11EdgeS001G011082P02LogP5_exact hBridge19
def q11EdgeS001G011082P02LogPositive : QI := ⟨((1416720547065 : Rat) / 1099511627776), ((1416720547067 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G011082P02LogPositive_exact : logPos q11EdgeS001G011082P02LogArgument q11EdgeS001G011082P02LogK = q11EdgeS001G011082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G011082P02LogArgument q11EdgeS001G011082P02LogK q11EdgeS001G011082P02LogDown q11EdgeS001G011082P02LogUp q11EdgeS001G011082P02LogY q11EdgeS001G011082P02LogH0 q11EdgeS001G011082P02LogP6 q11EdgeS001G011082P02LogPositive
    q11EdgeS001G011082P02LogDown_exact q11EdgeS001G011082P02LogUp_exact q11EdgeS001G011082P02LogY_exact q11EdgeS001G011082P02LogH0_exact q11EdgeS001G011082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P02LogDown = N3.frac (997075860447) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G011082P02LogUp = N3.frac (31158620639) (34359738368) := rfl
  have hBridge6 : q11EdgeS001G011082P02LogY = N3.frac (-102435767329) (2096587488223) := rfl
  have hBridge7 : q11EdgeS001G011082P02LogH0 = N3.frac (812982182669638853874874841104473672115703528783728875279722841121441179357455408816985525239078090451971298766969513311869236) (812334870517343665359572507332845425443150487091973851331468708610313011866166209297676992615096590908166948113045327722926255) := rfl
  have hBridge8 : q11EdgeS001G011082P02LogP6 = N3.frac (1334810149227675212512305596086242369978605669901687876707530332447062160436995281245801469806674773537896367071459701067571217709441) (7213663452728766838362639651508257588050074688679709936363800035156084615420167045687740153181684950050487054598557988128528612042499938595776117121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (997075860447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 997075860446 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G011082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2096587488223 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2096587488222 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-102435767329 : Int) * 1 < (0 : Int) * 2096587488223 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102435767328 rfl
  have hBridge16 : q11EdgeS001G011082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G011082P02LogY) = N3.frac (102435767329) (2096587488223) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-102435767329) (2096587488223))
  have hInt18 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (812334870517343665359572507332845425443150487091973851331468708610313011866166209297676992615096590908166948113045327722926255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1703131125773913491914306377278016639557370696411960440546239603982817650462299406588053914855661881762683920201477273109955825061909994865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-102435767329 : Int) * (812982182669638853874874841104473672115703528783728875279722841121441179357455408816985525239078090451971298766969513311869236 : Int) * (1703131125773913491914306377278016639557370696411960440546239603982817650462299406588053914855661881762683920201477273109955825061909994865 : Int) = (-83278453706569701707984909302373710457850441841634305429172548744722782081819659979069304406551060371999748409879233656051005272968990644 : Int) * 2096587488223 * 812334870517343665359572507332845425443150487091973851331468708610313011866166209297676992615096590908166948113045327722926255 := rfl
  have hBridge22 : (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogH0) = N3.frac (-83278453706569701707984909302373710457850441841634305429172548744722782081819659979069304406551060371999748409879233656051005272968990644) (1703131125773913491914306377278016639557370696411960440546239603982817650462299406588053914855661881762683920201477273109955825061909994865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1703131125773913491914306377278016639557370696411960440546239603982817650462299406588053914855661881762683920201477273109955825061909994865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1703131125773913491914306377278016639557370696411960440546239603982817650462299406588053914855661881762683920201477273109955825061909994865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-83278453706569701707984909302373710457850441841634305429172548744722782081819659979069304406551060371999748409879233656051005272968990644 : Int) * (1703131125773913491914306377278016639557370696411960440546239603982817650462299406588053914855661881762683920201477273109955825061909994865 : Int) = (-166556907413139403415969818604747420915700883683268610858345097489445564163639319958138608813102120743999496819758467312102010545937981288 : Int) * 1 * 1703131125773913491914306377278016639557370696411960440546239603982817650462299406588053914855661881762683920201477273109955825061909994865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogH0)) = N3.frac (-166556907413139403415969818604747420915700883683268610858345097489445564163639319958138608813102120743999496819758467312102010545937981288) (1703131125773913491914306377278016639557370696411960440546239603982817650462299406588053914855661881762683920201477273109955825061909994865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7213663452728766838362639651508257588050074688679709936363800035156084615420167045687740153181684950050487054598557988128528612042499938595776117121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15124076539242658960938943704959761830073186351886541747625194685651334539599020960097537611344290111193271870838568153928204055210973375986149983111969256165983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102435767329 : Int) * (1334810149227675212512305596086242369978605669901687876707530332447062160436995281245801469806674773537896367071459701067571217709441 : Int) * (15124076539242658960938943704959761830073186351886541747625194685651334539599020960097537611344290111193271870838568153928204055210973375986149983111969256165983 : Int) = (136732301874673907116491165590034976429029985109889477642792615716757278676124117593565836619242755713301718421446423054957618164421502602653089 : Int) * 2096587488223 * 7213663452728766838362639651508257588050074688679709936363800035156084615420167045687740153181684950050487054598557988128528612042499938595776117121 := rfl
  have hBridge32 : ((-q11EdgeS001G011082P02LogY) * q11EdgeS001G011082P02LogP6) = N3.frac (136732301874673907116491165590034976429029985109889477642792615716757278676124117593565836619242755713301718421446423054957618164421502602653089) (15124076539242658960938943704959761830073186351886541747625194685651334539599020960097537611344290111193271870838568153928204055210973375986149983111969256165983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2096587488223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-102435767329 : Int) * (-102435767329 : Int) * (4395679095773228163697729 : Int) = (10493086428281023794241 : Int) * 2096587488223 * 2096587488223 := rfl
  have hBridge37 : (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) = N3.frac (10493086428281023794241) (4395679095773228163697729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G011082P02LogY ^ 2) = (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogY) := pow_two q11EdgeS001G011082P02LogY
  have hBridge39 : (q11EdgeS001G011082P02LogY ^ 2) = N3.frac (10493086428281023794241) (4395679095773228163697729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4395679095773228163697729 - (10493086428281023794241 : Int) * 1) * (4395679095773228163697729 : Int) = (4385186009344947139903488 : Int) * 1 * 4395679095773228163697729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G011082P02LogY ^ 2)) = N3.frac (4385186009344947139903488) (4395679095773228163697729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15124076539242658960938943704959761830073186351886541747625194685651334539599020960097537611344290111193271870838568153928204055210973375986149983111969256165983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4395679095773228163697729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15087973302674090813404586074770899478889610542093303777525251078898195758214413375248154777793039705266609302317771589167793659186530224441046389621659350859776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4385186009344947139903488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (136732301874673907116491165590034976429029985109889477642792615716757278676124117593565836619242755713301718421446423054957618164421502602653089 : Int) * 4395679095773228163697729 * (15087973302674090813404586074770899478889610542093303777525251078898195758214413375248154777793039705266609302317771589167793659186530224441046389621659350859776 : Int) = (136732301874673907116491165590034976429029985109889477642792615716757278676124117593565836619242755713301718421446423054957618164421502602653089 : Int) * 15124076539242658960938943704959761830073186351886541747625194685651334539599020960097537611344290111193271870838568153928204055210973375986149983111969256165983 * (4385186009344947139903488 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G011082P02LogY) * q11EdgeS001G011082P02LogP6) / ((1 : Rat) - (q11EdgeS001G011082P02LogY ^ 2))) = N3.frac (136732301874673907116491165590034976429029985109889477642792615716757278676124117593565836619242755713301718421446423054957618164421502602653089) (15087973302674090813404586074770899478889610542093303777525251078898195758214413375248154777793039705266609302317771589167793659186530224441046389621659350859776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15087973302674090813404586074770899478889610542093303777525251078898195758214413375248154777793039705266609302317771589167793659186530224441046389621659350859776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7543986651337045406702293037385449739444805271046651888762625539449097879107206687624077388896519852633304651158885794583896829593265112220523194810829675429888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (136732301874673907116491165590034976429029985109889477642792615716757278676124117593565836619242755713301718421446423054957618164421502602653089 : Int) * (7543986651337045406702293037385449739444805271046651888762625539449097879107206687624077388896519852633304651158885794583896829593265112220523194810829675429888 : Int) = (136732301874673907116491165590034976429029985109889477642792615716757278676124117593565836619242755713301718421446423054957618164421502602653089 : Int) * 1 * 15087973302674090813404586074770899478889610542093303777525251078898195758214413375248154777793039705266609302317771589167793659186530224441046389621659350859776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G011082P02LogY) * q11EdgeS001G011082P02LogP6) / ((1 : Rat) - (q11EdgeS001G011082P02LogY ^ 2)))) = N3.frac (136732301874673907116491165590034976429029985109889477642792615716757278676124117593565836619242755713301718421446423054957618164421502602653089) (7543986651337045406702293037385449739444805271046651888762625539449097879107206687624077388896519852633304651158885794583896829593265112220523194810829675429888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G011082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G011082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G011082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G011082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((31158620639 : Int) * 1099511627776 - (997075860447 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G011082P02LogUp - q11EdgeS001G011082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (997075860447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (997075860447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (997075860447 : Int) = (1 : Int) * 1099511627776 * (997075860447 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G011082P02LogUp - q11EdgeS001G011082P02LogDown) / q11EdgeS001G011082P02LogDown) = N3.frac (1) (997075860447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1703131125773913491914306377278016639557370696411960440546239603982817650462299406588053914855661881762683920201477273109955825061909994865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7543986651337045406702293037385449739444805271046651888762625539449097879107206687624077388896519852633304651158885794583896829593265112220523194810829675429888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1244757797470612492105878351168599207008392869722697561645833214009101150052689103457972769167925775684495267441216156106342976882888743516386327143786896445931520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-166556907413139403415969818604747420915700883683268610858345097489445564163639319958138608813102120743999496819758467312102010545937981288 : Int) * 7543986651337045406702293037385449739444805271046651888762625539449097879107206687624077388896519852633304651158885794583896829593265112220523194810829675429888 - (136732301874673907116491165590034976429029985109889477642792615716757278676124117593565836619242755713301718421446423054957618164421502602653089 : Int) * 1703131125773913491914306377278016639557370696411960440546239603982817650462299406588053914855661881762683920201477273109955825061909994865) * (1244757797470612492105878351168599207008392869722697561645833214009101150052689103457972769167925775684495267441216156106342976882888743516386327143786896445931520 : Int) = (-121730503357976793139104834503393740942693958637583063716527618446060007640506219581240381255893268031808669145363361416197451601966843077121489731691187749415109 : Int) * 1703131125773913491914306377278016639557370696411960440546239603982817650462299406588053914855661881762683920201477273109955825061909994865 * 7543986651337045406702293037385449739444805271046651888762625539449097879107206687624077388896519852633304651158885794583896829593265112220523194810829675429888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P02LogY) * q11EdgeS001G011082P02LogP6) / ((1 : Rat) - (q11EdgeS001G011082P02LogY ^ 2))))) = N3.frac (-121730503357976793139104834503393740942693958637583063716527618446060007640506219581240381255893268031808669145363361416197451601966843077121489731691187749415109) (1244757797470612492105878351168599207008392869722697561645833214009101150052689103457972769167925775684495267441216156106342976882888743516386327143786896445931520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G011082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1244757797470612492105878351168599207008392869722697561645833214009101150052689103457972769167925775684495267441216156106342976882888743516386327143786896445931520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (118709354159413575373256526104793472958411490413923031010230370903883090024250898690984036366264894073915030235406509028085992515839456893576271738413514752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-121730503357976793139104834503393740942693958637583063716527618446060007640506219581240381255893268031808669145363361416197451601966843077121489731691187749415109 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1244757797470612492105878351168599207008392869722697561645833214009101150052689103457972769167925775684495267441216156106342976882888743516386327143786896445931520) * (118709354159413575373256526104793472958411490413923031010230370903883090024250898690984036366264894073915030235406509028085992515839456893576271738413514752000000000000000000000 : Int) = (152956982825808348705351820972556857621463745339275178020895786087303631488919623605404935593847456118852738547379980309352232957447374998203227471446426864619796875122234836043 : Int) * 1244757797470612492105878351168599207008392869722697561645833214009101150052689103457972769167925775684495267441216156106342976882888743516386327143786896445931520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P02LogY) * q11EdgeS001G011082P02LogP6) / ((1 : Rat) - (q11EdgeS001G011082P02LogY ^ 2))))) + ((q11EdgeS001G011082P02LogK : Rat) * L2.lo)) = N3.frac (152956982825808348705351820972556857621463745339275178020895786087303631488919623605404935593847456118852738547379980309352232957447374998203227471446426864619796875122234836043) (118709354159413575373256526104793472958411490413923031010230370903883090024250898690984036366264894073915030235406509028085992515839456893576271738413514752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1703131125773913491914306377278016639557370696411960440546239603982817650462299406588053914855661881762683920201477273109955825061909994865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7543986651337045406702293037385449739444805271046651888762625539449097879107206687624077388896519852633304651158885794583896829593265112220523194810829675429888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1244757797470612492105878351168599207008392869722697561645833214009101150052689103457972769167925775684495267441216156106342976882888743516386327143786896445931520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-166556907413139403415969818604747420915700883683268610858345097489445564163639319958138608813102120743999496819758467312102010545937981288 : Int) * 7543986651337045406702293037385449739444805271046651888762625539449097879107206687624077388896519852633304651158885794583896829593265112220523194810829675429888 + (136732301874673907116491165590034976429029985109889477642792615716757278676124117593565836619242755713301718421446423054957618164421502602653089 : Int) * 1703131125773913491914306377278016639557370696411960440546239603982817650462299406588053914855661881762683920201477273109955825061909994865) * (1244757797470612492105878351168599207008392869722697561645833214009101150052689103457972769167925775684495267441216156106342976882888743516386327143786896445931520 : Int) = (-121730503357976748017445215861004392500609313926040842136632532182532385518943033051338418134934462155082584795253976026630372524647234941107495472595328873895739 : Int) * 1703131125773913491914306377278016639557370696411960440546239603982817650462299406588053914855661881762683920201477273109955825061909994865 * 7543986651337045406702293037385449739444805271046651888762625539449097879107206687624077388896519852633304651158885794583896829593265112220523194810829675429888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P02LogY) * q11EdgeS001G011082P02LogP6) / ((1 : Rat) - (q11EdgeS001G011082P02LogY ^ 2))))) = N3.frac (-121730503357976748017445215861004392500609313926040842136632532182532385518943033051338418134934462155082584795253976026630372524647234941107495472595328873895739) (1244757797470612492105878351168599207008392869722697561645833214009101150052689103457972769167925775684495267441216156106342976882888743516386327143786896445931520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1244757797470612492105878351168599207008392869722697561645833214009101150052689103457972769167925775684495267441216156106342976882888743516386327143786896445931520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (997075860447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1244757797470612492105878351168599207008392869722697561645833214009101150052689103457972769167925775684495267441216156106342976882888743516386327143786896445931520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-121730503357976748017445215861004392500609313926040842136632532182532385518943033051338418134934462155082584795253976026630372524647234941107495472595328873895739 : Int) * 997075860447 + (1 : Int) * 1244757797470612492105878351168599207008392869722697561645833214009101150052689103457972769167925775684495267441216156106342976882888743516386327143786896445931520) * (1244757797470612492105878351168599207008392869722697561645833214009101150052689103457972769167925775684495267441216156106342976882888743516386327143786896445931520 : Int) = (-121730503356728339699834784520169387687820694155733816718932160618092176200562456086275227055296122142949919392782800129806834413689236779077312969642248906315579 : Int) * 1244757797470612492105878351168599207008392869722697561645833214009101150052689103457972769167925775684495267441216156106342976882888743516386327143786896445931520 * 997075860447 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P02LogY) * q11EdgeS001G011082P02LogP6) / ((1 : Rat) - (q11EdgeS001G011082P02LogY ^ 2))))) + ((q11EdgeS001G011082P02LogUp - q11EdgeS001G011082P02LogDown) / q11EdgeS001G011082P02LogDown)) = N3.frac (-121730503356728339699834784520169387687820694155733816718932160618092176200562456086275227055296122142949919392782800129806834413689236779077312969642248906315579) (1244757797470612492105878351168599207008392869722697561645833214009101150052689103457972769167925775684495267441216156106342976882888743516386327143786896445931520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G011082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1244757797470612492105878351168599207008392869722697561645833214009101150052689103457972769167925775684495267441216156106342976882888743516386327143786896445931520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (118709354159413575373256526104793472958411490413923031010230370903883090024250898690984036366264894073915030235406509028085992515839456893576271738413514752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-121730503356728339699834784520169387687820694155733816718932160618092176200562456086275227055296122142949919392782800129806834413689236779077312969642248906315579 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1244757797470612492105878351168599207008392869722697561645833214009101150052689103457972769167925775684495267441216156106342976882888743516386327143786896445931520) * (118709354159413575373256526104793472958411490413923031010230370903883090024250898690984036366264894073915030235406509028085992515839456893576271738413514752000000000000000000000 : Int) = (152956982825927410503615329347549760209267111159605458840942424916288199757050443872413083453487818295344923690938140408168113515762655779973634453469162110337065118367128271797 : Int) * 1244757797470612492105878351168599207008392869722697561645833214009101150052689103457972769167925775684495267441216156106342976882888743516386327143786896445931520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P02LogY) * q11EdgeS001G011082P02LogP6) / ((1 : Rat) - (q11EdgeS001G011082P02LogY ^ 2))))) + ((q11EdgeS001G011082P02LogUp - q11EdgeS001G011082P02LogDown) / q11EdgeS001G011082P02LogDown)) + ((q11EdgeS001G011082P02LogK : Rat) * L2.hi)) = N3.frac (152956982825927410503615329347549760209267111159605458840942424916288199757050443872413083453487818295344923690938140408168113515762655779973634453469162110337065118367128271797) (118709354159413575373256526104793472958411490413923031010230370903883090024250898690984036366264894073915030235406509028085992515839456893576271738413514752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (118709354159413575373256526104793472958411490413923031010230370903883090024250898690984036366264894073915030235406509028085992515839456893576271738413514752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1416720547065 : Int) * 118709354159413575373256526104793472958411490413923031010230370903883090024250898690984036366264894073915030235406509028085992515839456893576271738413514752000000000000000000000 ≤ (152956982825808348705351820972556857621463745339275178020895786087303631488919623605404935593847456118852738547379980309352232957447374998203227471446426864619796875122234836043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52980025644405646537263419605063581160944584130773223883200073178688547699218262419002244775327700433978646998852928279746778152854530838568168454161042640126623548571404730368 rfl
  have hInt115 : (152956982825808348705351820972556857621463745339275178020895786087303631488919623605404935593847456118852738547379980309352232957447374998203227471446426864619796875122234836043 : Int) * 1099511627776 < ((1416720547065 : Int)+1) * 118709354159413575373256526104793472958411490413923031010230370903883090024250898690984036366264894073915030235406509028085992515839456893576271738413514752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65729328515007928835993106499729891797466906283149807127030297725194542325032636271981791590937193639936383236553580748339214362984926055008103284252472111873376451428595269631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P02LogY) * q11EdgeS001G011082P02LogP6) / ((1 : Rat) - (q11EdgeS001G011082P02LogY ^ 2))))) + ((q11EdgeS001G011082P02LogK : Rat) * L2.lo))) = N3.frac (1416720547065) 1099511627776 := root129_rdn_cert (1416720547065 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (118709354159413575373256526104793472958411490413923031010230370903883090024250898690984036366264894073915030235406509028085992515839456893576271738413514752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1416720547067 : Int)-1) * 118709354159413575373256526104793472958411490413923031010230370903883090024250898690984036366264894073915030235406509028085992515839456893576271738413514752000000000000000000000 < (152956982825927410503615329347549760209267111159605458840942424916288199757050443872413083453487818295344923690938140408168113515762655779973634453469162110337065118367128271797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65180503099639894733061830262951625525481712109522183967358847951920874367186966336083199034167495296860467540108262043686850215885081854805095774228466690351321294109222633471 rfl
  have hInt119 : (152956982825927410503615329347549760209267111159605458840942424916288199757050443872413083453487818295344923690938140408168113515762655779973634453469162110337065118367128271797 : Int) * 1099511627776 ≤ (1416720547067 : Int) * 118709354159413575373256526104793472958411490413923031010230370903883090024250898690984036366264894073915030235406509028085992515839456893576271738413514752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53528851059773680640194695841841847432929778304400847042871522951962215657063932354900837332097398777054562695298246984399142299954375038771175964185048061648678705890777366528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P02LogY) * q11EdgeS001G011082P02LogP6) / ((1 : Rat) - (q11EdgeS001G011082P02LogY ^ 2))))) + ((q11EdgeS001G011082P02LogUp - q11EdgeS001G011082P02LogDown) / q11EdgeS001G011082P02LogDown)) + ((q11EdgeS001G011082P02LogK : Rat) * L2.hi))) = N3.frac (1416720547067) 1099511627776 := root129_rup_cert (1416720547067 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G011082P02LogPositive.lo = N3.frac (1416720547065) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G011082P02LogPositive.hi = N3.frac (1416720547067) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1416720547065 : Int) * 1099511627776 = (1416720547065 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P02LogY) * q11EdgeS001G011082P02LogP6) / ((1 : Rat) - (q11EdgeS001G011082P02LogY ^ 2))))) + ((q11EdgeS001G011082P02LogK : Rat) * L2.lo))) = q11EdgeS001G011082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1416720547067 : Int) * 1099511627776 = (1416720547067 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G011082P02LogY * q11EdgeS001G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P02LogY) * q11EdgeS001G011082P02LogP6) / ((1 : Rat) - (q11EdgeS001G011082P02LogY ^ 2))))) + ((q11EdgeS001G011082P02LogUp - q11EdgeS001G011082P02LogDown) / q11EdgeS001G011082P02LogDown)) + ((q11EdgeS001G011082P02LogK : Rat) * L2.hi))) = q11EdgeS001G011082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G011082P02LogValue : QI := ⟨((1416720547065 : Rat) / 1099511627776), ((1416720547067 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G011082P02LogValue_exact : logI q11EdgeS001G011082P02LogArgument = q11EdgeS001G011082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G011082P02LogArgument q11EdgeS001G011082P02LogK q11EdgeS001G011082P02LogPositive q11EdgeS001G011082P02LogValue q11EdgeS001G011082P02LogK_exact q11EdgeS001G011082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P02LogArgument = N3.frac (90967015055079302642609610896549825817316841) (25078154723405459334410359353144696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25078154723405459334410359353144696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25078154723405459334410359353144696024999999 rfl
  have hInt7 : (0 : Int) * 25078154723405459334410359353144696025000000 < (90967015055079302642609610896549825817316841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90967015055079302642609610896549825817316840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G011082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082P02LogPositive.lo = N3.frac (1416720547065) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G011082P02LogPositive.hi = N3.frac (1416720547067) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G011082P02LogValue.lo = N3.frac (1416720547065) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G011082P02LogValue.hi = N3.frac (1416720547067) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1416720547065 : Int) * 1099511627776 = (1416720547065 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G011082P02LogPositive.lo = q11EdgeS001G011082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1416720547067 : Int) * 1099511627776 = (1416720547067 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G011082P02LogPositive.hi = q11EdgeS001G011082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G011082P02AtanMagnitude : Rat := ((9526922345214555402029 : Rat) / 452510423450000000000)
def q11EdgeS001G011082P02AtanReduced : Rat := ((452510423450000000000 : Rat) / 9526922345214555402029)
def q11EdgeS001G011082P02AtanRatio : Rat := ((452510423450000000000 : Rat) / 9526922345214555402029)
def q11EdgeS001G011082P02AtanDown : Rat := ((52224680147 : Rat) / 1099511627776)
def q11EdgeS001G011082P02AtanUp : Rat := ((13056170037 : Rat) / 274877906944)
def q11EdgeS001G011082P02AtanIndex : Nat := 0
theorem q11EdgeS001G011082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G011082P02AtanArgument = q11EdgeS001G011082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G011082P02AtanArgument = N3.frac (9526922345214555402029) (452510423450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt5 : (0 : Int) * 452510423450000000000 ≤ (9526922345214555402029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9526922345214555402029 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G011082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G011082P02AtanMagnitude = N3.frac (9526922345214555402029) (452510423450000000000) := rfl
  have hInt8 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9526922345214555402029 : Int) * 452510423450000000000 = (9526922345214555402029 : Int) * 452510423450000000000 := rfl
  have hBridge11 : q11EdgeS001G011082P02AtanArgument = q11EdgeS001G011082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G011082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G011082P02AtanMagnitude = q11EdgeS001G011082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G011082P02AtanMagnitude = N3.frac (9526922345214555402029) (452510423450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt5 : (1 : Int) * 452510423450000000000 < (9526922345214555402029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9074411921764555402028 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G011082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9526922345214555402029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9526922345214555402029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 452510423450000000000 * (9526922345214555402029 : Int) = (452510423450000000000 : Int) * 1 * (9526922345214555402029 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G011082P02AtanMagnitude) = N3.frac (452510423450000000000) (9526922345214555402029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G011082P02AtanReduced = N3.frac (452510423450000000000) (9526922345214555402029) := rfl
  have hInt14 : (9526922345214555402029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9526922345214555402029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (452510423450000000000 : Int) * 9526922345214555402029 = (452510423450000000000 : Int) * 9526922345214555402029 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G011082P02AtanMagnitude) = q11EdgeS001G011082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G011082P02AtanIndex_exact : atIdx q11EdgeS001G011082P02AtanReduced = q11EdgeS001G011082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G011082P02AtanReduced = N3.frac (452510423450000000000) (9526922345214555402029) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9526922345214555402029 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9526922345214555402028 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (452510423450000000000 : Int) * 8 < (1 : Int) * 9526922345214555402029 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5906838957614555402028 rfl
  have hBridge13 : q11EdgeS001G011082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G011082P02AtanIndex]
theorem q11EdgeS001G011082P02AtanRatio_exact : (q11EdgeS001G011082P02AtanReduced - (q11EdgeS001G011082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G011082P02AtanReduced * ((q11EdgeS001G011082P02AtanIndex : Rat) / 4)) = q11EdgeS001G011082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G011082P02AtanReduced = N3.frac (452510423450000000000) (9526922345214555402029) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G011082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G011082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G011082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G011082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9526922345214555402029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9526922345214555402029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((452510423450000000000 : Int) * 1 - (0 : Int) * 9526922345214555402029) * (9526922345214555402029 : Int) = (452510423450000000000 : Int) * 9526922345214555402029 * 1 := rfl
  have hBridge16 : (q11EdgeS001G011082P02AtanReduced - ((q11EdgeS001G011082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (452510423450000000000) (9526922345214555402029) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9526922345214555402029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (452510423450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9526922345214555402029 * 1 := rfl
  have hBridge22 : (q11EdgeS001G011082P02AtanReduced * ((q11EdgeS001G011082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G011082P02AtanReduced * ((q11EdgeS001G011082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9526922345214555402029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9526922345214555402029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (452510423450000000000 : Int) * 1 * (9526922345214555402029 : Int) = (452510423450000000000 : Int) * 9526922345214555402029 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082P02AtanReduced - ((q11EdgeS001G011082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082P02AtanReduced * ((q11EdgeS001G011082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (452510423450000000000) (9526922345214555402029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G011082P02AtanRatio = N3.frac (452510423450000000000) (9526922345214555402029) := rfl
  have hInt35 : (9526922345214555402029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9526922345214555402029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (452510423450000000000 : Int) * 9526922345214555402029 = (452510423450000000000 : Int) * 9526922345214555402029 := rfl
  have hBridge38 : ((q11EdgeS001G011082P02AtanReduced - ((q11EdgeS001G011082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082P02AtanReduced * ((q11EdgeS001G011082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G011082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G011082P02AtanDown_exact : rdn q11EdgeS001G011082P02AtanRatio = q11EdgeS001G011082P02AtanDown := by
  have hBridge1 : q11EdgeS001G011082P02AtanRatio = N3.frac (452510423450000000000) (9526922345214555402029) := rfl
  have hInt2 : 0 < (9526922345214555402029 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (52224680147 : Int) * 9526922345214555402029 ≤ (452510423450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8979269787424480181737 rfl
  have hInt4 : (452510423450000000000 : Int) * 1099511627776 < ((52224680147 : Int)+1) * 9526922345214555402029 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 547652557790075220291 rfl
  have hBridge5 : (rdn q11EdgeS001G011082P02AtanRatio) = N3.frac (52224680147) 1099511627776 := root129_rdn_cert (52224680147 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082P02AtanDown = N3.frac (52224680147) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52224680147 : Int) * 1099511627776 = (52224680147 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G011082P02AtanRatio) = q11EdgeS001G011082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G011082P02AtanUp_exact : rup q11EdgeS001G011082P02AtanRatio = q11EdgeS001G011082P02AtanUp := by
  have hBridge1 : q11EdgeS001G011082P02AtanRatio = N3.frac (452510423450000000000) (9526922345214555402029) := rfl
  have hInt2 : 0 < (9526922345214555402029 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((52224680148 : Int)-1) * 9526922345214555402029 < (452510423450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8979269787424480181736 rfl
  have hInt4 : (452510423450000000000 : Int) * 1099511627776 ≤ (52224680148 : Int) * 9526922345214555402029 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 547652557790075220292 rfl
  have hBridge5 : (rup q11EdgeS001G011082P02AtanRatio) = N3.frac (52224680148) 1099511627776 := root129_rup_cert (52224680148 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082P02AtanUp = N3.frac (13056170037) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52224680148 : Int) * 274877906944 = (13056170037 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G011082P02AtanRatio) = q11EdgeS001G011082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G011082P02AtanH0 : Rat := ((8940776205550271158749295418555492096365049996168518788571237097622919012312018072489230681249131111236342090360662216795373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G011082P02AtanH1 : Rat := ((2463730880747846613805925033341199858842408173681820038543937830876601814493030840856103744384087963 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G011082P02AtanH2 : Rat := ((1222455340051110961751389465600579922947422510032467411278082215011370339613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G011082P02AtanH3 : Rat := ((144435242868228417453165580756620507957779773670959 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G011082P02AtanH4 : Rat := ((13273637260812812818293455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G011082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082P02AtanP1 : Rat := ((2727417216456455941609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G011082P02AtanP2 : Rat := ((7438804672623082243188106707718158817508881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G011082P02AtanP3 : Rat := ((20288723933968924980342738950337861608077385403129118272574929529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G011082P02AtanP4 : Rat := ((55335814957439001787724088186193079489618254517759951321845137183495488243166513872161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G011082P02AtanP5 : Rat := ((150923854401567802266792661397121851510161035651121354496381520834190171997108155589672494773071209906647049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G011082P02AtanP6 : Rat := ((411632318868803491365861380186514319549003167780838186118025185910806269598591611889193061230441666330909264172943051739316161841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G011082P02AtanH6_exact : hsum (-q11EdgeS001G011082P02AtanDown ^ 2) 6 0 = q11EdgeS001G011082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G011082P02AtanDown = N3.frac (52224680147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52224680147 : Int) * (52224680147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2727417216456455941609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P02AtanDown ^ 2) = (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) := pow_two q11EdgeS001G011082P02AtanDown
  have hBridge8 : (q11EdgeS001G011082P02AtanDown ^ 2) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P02AtanDown ^ 2)) = N3.frac (-2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G011082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G011082P02AtanH5_exact : hsum (-q11EdgeS001G011082P02AtanDown ^ 2) 5 1 = q11EdgeS001G011082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G011082P02AtanDown = N3.frac (52224680147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52224680147 : Int) * (52224680147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2727417216456455941609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P02AtanDown ^ 2) = (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) := pow_two q11EdgeS001G011082P02AtanDown
  have hBridge8 : (q11EdgeS001G011082P02AtanDown ^ 2) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P02AtanDown ^ 2)) = N3.frac (-2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2727417216456455941609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P02AtanDown ^ 2)) * q11EdgeS001G011082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082P02AtanDown ^ 2)) * q11EdgeS001G011082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082P02AtanDown ^ 2)) * q11EdgeS001G011082P02AtanH6)) = q11EdgeS001G011082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P02AtanDown ^ 2) 5 0 q11EdgeS001G011082P02AtanH6 q11EdgeS001G011082P02AtanH5 q11EdgeS001G011082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ebabe570c5aaef0e : q11EdgeS001G011082P02AtanH4 = N3.frac (13273637260812812818293455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G011082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P02AtanH4_exact : hsum (-q11EdgeS001G011082P02AtanDown ^ 2) 4 2 = q11EdgeS001G011082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G011082P02AtanDown = N3.frac (52224680147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52224680147 : Int) * (52224680147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2727417216456455941609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P02AtanDown ^ 2) = (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) := pow_two q11EdgeS001G011082P02AtanDown
  have hBridge8 : (q11EdgeS001G011082P02AtanDown ^ 2) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P02AtanDown ^ 2)) = N3.frac (-2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P02AtanH4 = N3.frac (13273637260812812818293455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ebabe570c5aaef0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2727417216456455941609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2727417216456455941609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P02AtanDown ^ 2)) * q11EdgeS001G011082P02AtanH5) = N3.frac (-2727417216456455941609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2727417216456455941609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13273637260812812818293455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082P02AtanDown ^ 2)) * q11EdgeS001G011082P02AtanH5)) = N3.frac (13273637260812812818293455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13273637260812812818293455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13273637260812812818293455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082P02AtanDown ^ 2)) * q11EdgeS001G011082P02AtanH5)) = q11EdgeS001G011082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P02AtanDown ^ 2) 4 1 q11EdgeS001G011082P02AtanH5 q11EdgeS001G011082P02AtanH4 q11EdgeS001G011082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_47bcd35c810037b6 : q11EdgeS001G011082P02AtanH3 = N3.frac (144435242868228417453165580756620507957779773670959) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G011082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P02AtanH3_exact : hsum (-q11EdgeS001G011082P02AtanDown ^ 2) 3 3 = q11EdgeS001G011082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G011082P02AtanDown = N3.frac (52224680147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52224680147 : Int) * (52224680147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2727417216456455941609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P02AtanDown ^ 2) = (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) := pow_two q11EdgeS001G011082P02AtanDown
  have hBridge8 : (q11EdgeS001G011082P02AtanDown ^ 2) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P02AtanDown ^ 2)) = N3.frac (-2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P02AtanH3 = N3.frac (144435242868228417453165580756620507957779773670959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_47bcd35c810037b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P02AtanH4 = N3.frac (13273637260812812818293455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ebabe570c5aaef0e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2727417216456455941609 : Int) * (13273637260812812818293455 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-36202746790138778428459668898787284022506869095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P02AtanDown ^ 2)) * q11EdgeS001G011082P02AtanH4) = N3.frac (-36202746790138778428459668898787284022506869095) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-36202746790138778428459668898787284022506869095 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144435242868228417453165580756620507957779773670959 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082P02AtanDown ^ 2)) * q11EdgeS001G011082P02AtanH4)) = N3.frac (144435242868228417453165580756620507957779773670959) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144435242868228417453165580756620507957779773670959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144435242868228417453165580756620507957779773670959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082P02AtanDown ^ 2)) * q11EdgeS001G011082P02AtanH4)) = q11EdgeS001G011082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P02AtanDown ^ 2) 3 2 q11EdgeS001G011082P02AtanH4 q11EdgeS001G011082P02AtanH3 q11EdgeS001G011082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1b326c18ee62cce4 : q11EdgeS001G011082P02AtanH2 = N3.frac (1222455340051110961751389465600579922947422510032467411278082215011370339613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G011082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P02AtanH2_exact : hsum (-q11EdgeS001G011082P02AtanDown ^ 2) 2 4 = q11EdgeS001G011082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G011082P02AtanDown = N3.frac (52224680147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52224680147 : Int) * (52224680147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2727417216456455941609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P02AtanDown ^ 2) = (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) := pow_two q11EdgeS001G011082P02AtanDown
  have hBridge8 : (q11EdgeS001G011082P02AtanDown ^ 2) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P02AtanDown ^ 2)) = N3.frac (-2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P02AtanH2 = N3.frac (1222455340051110961751389465600579922947422510032467411278082215011370339613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1b326c18ee62cce4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P02AtanH3 = N3.frac (144435242868228417453165580756620507957779773670959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_47bcd35c810037b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2727417216456455941609 : Int) * (144435242868228417453165580756620507957779773670959 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-393935168061875729967140482852521704204766100467305340038176496883033031 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P02AtanDown ^ 2)) * q11EdgeS001G011082P02AtanH3) = N3.frac (-393935168061875729967140482852521704204766100467305340038176496883033031) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-393935168061875729967140482852521704204766100467305340038176496883033031 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222455340051110961751389465600579922947422510032467411278082215011370339613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082P02AtanDown ^ 2)) * q11EdgeS001G011082P02AtanH3)) = N3.frac (1222455340051110961751389465600579922947422510032467411278082215011370339613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222455340051110961751389465600579922947422510032467411278082215011370339613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222455340051110961751389465600579922947422510032467411278082215011370339613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082P02AtanDown ^ 2)) * q11EdgeS001G011082P02AtanH3)) = q11EdgeS001G011082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P02AtanDown ^ 2) 2 3 q11EdgeS001G011082P02AtanH3 q11EdgeS001G011082P02AtanH2 q11EdgeS001G011082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_60d814130daa926c : q11EdgeS001G011082P02AtanH1 = N3.frac (2463730880747846613805925033341199858842408173681820038543937830876601814493030840856103744384087963) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G011082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P02AtanH1_exact : hsum (-q11EdgeS001G011082P02AtanDown ^ 2) 1 5 = q11EdgeS001G011082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G011082P02AtanDown = N3.frac (52224680147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52224680147 : Int) * (52224680147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2727417216456455941609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P02AtanDown ^ 2) = (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) := pow_two q11EdgeS001G011082P02AtanDown
  have hBridge8 : (q11EdgeS001G011082P02AtanDown ^ 2) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P02AtanDown ^ 2)) = N3.frac (-2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P02AtanH1 = N3.frac (2463730880747846613805925033341199858842408173681820038543937830876601814493030840856103744384087963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_60d814130daa926c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P02AtanH2 = N3.frac (1222455340051110961751389465600579922947422510032467411278082215011370339613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1b326c18ee62cce4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2727417216456455941609 : Int) * (1222455340051110961751389465600579922947422510032467411278082215011370339613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3334145740804531360325037284632833523715549640113910744895226158061968783608994420417466027657317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P02AtanDown ^ 2)) * q11EdgeS001G011082P02AtanH2) = N3.frac (-3334145740804531360325037284632833523715549640113910744895226158061968783608994420417466027657317) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3334145740804531360325037284632833523715549640113910744895226158061968783608994420417466027657317 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463730880747846613805925033341199858842408173681820038543937830876601814493030840856103744384087963 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082P02AtanDown ^ 2)) * q11EdgeS001G011082P02AtanH2)) = N3.frac (2463730880747846613805925033341199858842408173681820038543937830876601814493030840856103744384087963) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463730880747846613805925033341199858842408173681820038543937830876601814493030840856103744384087963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463730880747846613805925033341199858842408173681820038543937830876601814493030840856103744384087963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082P02AtanDown ^ 2)) * q11EdgeS001G011082P02AtanH2)) = q11EdgeS001G011082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P02AtanDown ^ 2) 1 4 q11EdgeS001G011082P02AtanH2 q11EdgeS001G011082P02AtanH1 q11EdgeS001G011082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5b014f226d8dea97 : q11EdgeS001G011082P02AtanH0 = N3.frac (8940776205550271158749295418555492096365049996168518788571237097622919012312018072489230681249131111236342090360662216795373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G011082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P02AtanH0_exact : hsum (-q11EdgeS001G011082P02AtanDown ^ 2) 0 6 = q11EdgeS001G011082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G011082P02AtanDown = N3.frac (52224680147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52224680147 : Int) * (52224680147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2727417216456455941609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P02AtanDown ^ 2) = (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) := pow_two q11EdgeS001G011082P02AtanDown
  have hBridge8 : (q11EdgeS001G011082P02AtanDown ^ 2) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P02AtanDown ^ 2)) = N3.frac (-2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P02AtanH0 = N3.frac (8940776205550271158749295418555492096365049996168518788571237097622919012312018072489230681249131111236342090360662216795373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b014f226d8dea97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P02AtanH1 = N3.frac (2463730880747846613805925033341199858842408173681820038543937830876601814493030840856103744384087963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_60d814130daa926c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2727417216456455941609 : Int) * (2463730880747846613805925033341199858842408173681820038543937830876601814493030840856103744384087963 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-6719622020867104408464512434944048187380575984740683386997572790424997976336666902490467866546474689062400524907847752467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P02AtanDown ^ 2)) * q11EdgeS001G011082P02AtanH1) = N3.frac (-6719622020867104408464512434944048187380575984740683386997572790424997976336666902490467866546474689062400524907847752467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-6719622020867104408464512434944048187380575984740683386997572790424997976336666902490467866546474689062400524907847752467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8940776205550271158749295418555492096365049996168518788571237097622919012312018072489230681249131111236342090360662216795373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082P02AtanDown ^ 2)) * q11EdgeS001G011082P02AtanH1)) = N3.frac (8940776205550271158749295418555492096365049996168518788571237097622919012312018072489230681249131111236342090360662216795373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8940776205550271158749295418555492096365049996168518788571237097622919012312018072489230681249131111236342090360662216795373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8940776205550271158749295418555492096365049996168518788571237097622919012312018072489230681249131111236342090360662216795373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082P02AtanDown ^ 2)) * q11EdgeS001G011082P02AtanH1)) = q11EdgeS001G011082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P02AtanDown ^ 2) 0 5 q11EdgeS001G011082P02AtanH1 q11EdgeS001G011082P02AtanH0 q11EdgeS001G011082P02AtanH1_exact hBridge33
theorem q11EdgeS001G011082P02AtanP0_exact : (q11EdgeS001G011082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G011082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G011082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2cbb487850d254be : q11EdgeS001G011082P02AtanP1 = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G011082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P02AtanP1_exact : (q11EdgeS001G011082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G011082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G011082P02AtanP1 = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2cbb487850d254be
  have hBridge2 : q11EdgeS001G011082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082P02AtanDown = N3.frac (52224680147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52224680147 : Int) * (52224680147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2727417216456455941609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P02AtanDown ^ 2) = (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) := pow_two q11EdgeS001G011082P02AtanDown
  have hBridge10 : (q11EdgeS001G011082P02AtanDown ^ 2) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2727417216456455941609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2727417216456455941609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P02AtanP0 * (q11EdgeS001G011082P02AtanDown ^ 2)) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2727417216456455941609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2727417216456455941609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P02AtanP0 * (q11EdgeS001G011082P02AtanDown ^ 2)) = q11EdgeS001G011082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P02AtanDown ^ 2) 0 q11EdgeS001G011082P02AtanP0 q11EdgeS001G011082P02AtanP1 q11EdgeS001G011082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f435382c9550cee7 : q11EdgeS001G011082P02AtanP2 = N3.frac (7438804672623082243188106707718158817508881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G011082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P02AtanP2_exact : (q11EdgeS001G011082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G011082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G011082P02AtanP2 = N3.frac (7438804672623082243188106707718158817508881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f435382c9550cee7
  have hBridge2 : q11EdgeS001G011082P02AtanP1 = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2cbb487850d254be
  have hBridge3 : q11EdgeS001G011082P02AtanDown = N3.frac (52224680147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52224680147 : Int) * (52224680147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2727417216456455941609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P02AtanDown ^ 2) = (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) := pow_two q11EdgeS001G011082P02AtanDown
  have hBridge10 : (q11EdgeS001G011082P02AtanDown ^ 2) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2727417216456455941609 : Int) * (2727417216456455941609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7438804672623082243188106707718158817508881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P02AtanP1 * (q11EdgeS001G011082P02AtanDown ^ 2)) = N3.frac (7438804672623082243188106707718158817508881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7438804672623082243188106707718158817508881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7438804672623082243188106707718158817508881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P02AtanP1 * (q11EdgeS001G011082P02AtanDown ^ 2)) = q11EdgeS001G011082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P02AtanDown ^ 2) 1 q11EdgeS001G011082P02AtanP1 q11EdgeS001G011082P02AtanP2 q11EdgeS001G011082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e7e1a51b98ac4530 : q11EdgeS001G011082P02AtanP3 = N3.frac (20288723933968924980342738950337861608077385403129118272574929529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G011082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P02AtanP3_exact : (q11EdgeS001G011082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G011082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G011082P02AtanP3 = N3.frac (20288723933968924980342738950337861608077385403129118272574929529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e7e1a51b98ac4530
  have hBridge2 : q11EdgeS001G011082P02AtanP2 = N3.frac (7438804672623082243188106707718158817508881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f435382c9550cee7
  have hBridge3 : q11EdgeS001G011082P02AtanDown = N3.frac (52224680147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52224680147 : Int) * (52224680147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2727417216456455941609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P02AtanDown ^ 2) = (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) := pow_two q11EdgeS001G011082P02AtanDown
  have hBridge10 : (q11EdgeS001G011082P02AtanDown ^ 2) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7438804672623082243188106707718158817508881 : Int) * (2727417216456455941609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (20288723933968924980342738950337861608077385403129118272574929529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P02AtanP2 * (q11EdgeS001G011082P02AtanDown ^ 2)) = N3.frac (20288723933968924980342738950337861608077385403129118272574929529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20288723933968924980342738950337861608077385403129118272574929529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (20288723933968924980342738950337861608077385403129118272574929529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P02AtanP2 * (q11EdgeS001G011082P02AtanDown ^ 2)) = q11EdgeS001G011082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P02AtanDown ^ 2) 2 q11EdgeS001G011082P02AtanP2 q11EdgeS001G011082P02AtanP3 q11EdgeS001G011082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6e533005fa366283 : q11EdgeS001G011082P02AtanP4 = N3.frac (55335814957439001787724088186193079489618254517759951321845137183495488243166513872161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G011082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P02AtanP4_exact : (q11EdgeS001G011082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G011082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G011082P02AtanP4 = N3.frac (55335814957439001787724088186193079489618254517759951321845137183495488243166513872161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e533005fa366283
  have hBridge2 : q11EdgeS001G011082P02AtanP3 = N3.frac (20288723933968924980342738950337861608077385403129118272574929529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e7e1a51b98ac4530
  have hBridge3 : q11EdgeS001G011082P02AtanDown = N3.frac (52224680147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52224680147 : Int) * (52224680147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2727417216456455941609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P02AtanDown ^ 2) = (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) := pow_two q11EdgeS001G011082P02AtanDown
  have hBridge10 : (q11EdgeS001G011082P02AtanDown ^ 2) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20288723933968924980342738950337861608077385403129118272574929529 : Int) * (2727417216456455941609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (55335814957439001787724088186193079489618254517759951321845137183495488243166513872161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P02AtanP3 * (q11EdgeS001G011082P02AtanDown ^ 2)) = N3.frac (55335814957439001787724088186193079489618254517759951321845137183495488243166513872161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55335814957439001787724088186193079489618254517759951321845137183495488243166513872161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (55335814957439001787724088186193079489618254517759951321845137183495488243166513872161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P02AtanP3 * (q11EdgeS001G011082P02AtanDown ^ 2)) = q11EdgeS001G011082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P02AtanDown ^ 2) 3 q11EdgeS001G011082P02AtanP3 q11EdgeS001G011082P02AtanP4 q11EdgeS001G011082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_667588cb68c3dec1 : q11EdgeS001G011082P02AtanP5 = N3.frac (150923854401567802266792661397121851510161035651121354496381520834190171997108155589672494773071209906647049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G011082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P02AtanP5_exact : (q11EdgeS001G011082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G011082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G011082P02AtanP5 = N3.frac (150923854401567802266792661397121851510161035651121354496381520834190171997108155589672494773071209906647049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_667588cb68c3dec1
  have hBridge2 : q11EdgeS001G011082P02AtanP4 = N3.frac (55335814957439001787724088186193079489618254517759951321845137183495488243166513872161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e533005fa366283
  have hBridge3 : q11EdgeS001G011082P02AtanDown = N3.frac (52224680147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52224680147 : Int) * (52224680147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2727417216456455941609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P02AtanDown ^ 2) = (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) := pow_two q11EdgeS001G011082P02AtanDown
  have hBridge10 : (q11EdgeS001G011082P02AtanDown ^ 2) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55335814957439001787724088186193079489618254517759951321845137183495488243166513872161 : Int) * (2727417216456455941609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (150923854401567802266792661397121851510161035651121354496381520834190171997108155589672494773071209906647049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P02AtanP4 * (q11EdgeS001G011082P02AtanDown ^ 2)) = N3.frac (150923854401567802266792661397121851510161035651121354496381520834190171997108155589672494773071209906647049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (150923854401567802266792661397121851510161035651121354496381520834190171997108155589672494773071209906647049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (150923854401567802266792661397121851510161035651121354496381520834190171997108155589672494773071209906647049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P02AtanP4 * (q11EdgeS001G011082P02AtanDown ^ 2)) = q11EdgeS001G011082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P02AtanDown ^ 2) 4 q11EdgeS001G011082P02AtanP4 q11EdgeS001G011082P02AtanP5 q11EdgeS001G011082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0abecc6ddf3b3089 : q11EdgeS001G011082P02AtanP6 = N3.frac (411632318868803491365861380186514319549003167780838186118025185910806269598591611889193061230441666330909264172943051739316161841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G011082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P02AtanP6_exact : (q11EdgeS001G011082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G011082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G011082P02AtanP6 = N3.frac (411632318868803491365861380186514319549003167780838186118025185910806269598591611889193061230441666330909264172943051739316161841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0abecc6ddf3b3089
  have hBridge2 : q11EdgeS001G011082P02AtanP5 = N3.frac (150923854401567802266792661397121851510161035651121354496381520834190171997108155589672494773071209906647049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_667588cb68c3dec1
  have hBridge3 : q11EdgeS001G011082P02AtanDown = N3.frac (52224680147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52224680147 : Int) * (52224680147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2727417216456455941609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P02AtanDown ^ 2) = (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanDown) := pow_two q11EdgeS001G011082P02AtanDown
  have hBridge10 : (q11EdgeS001G011082P02AtanDown ^ 2) = N3.frac (2727417216456455941609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (150923854401567802266792661397121851510161035651121354496381520834190171997108155589672494773071209906647049 : Int) * (2727417216456455941609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (411632318868803491365861380186514319549003167780838186118025185910806269598591611889193061230441666330909264172943051739316161841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P02AtanP5 * (q11EdgeS001G011082P02AtanDown ^ 2)) = N3.frac (411632318868803491365861380186514319549003167780838186118025185910806269598591611889193061230441666330909264172943051739316161841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (411632318868803491365861380186514319549003167780838186118025185910806269598591611889193061230441666330909264172943051739316161841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (411632318868803491365861380186514319549003167780838186118025185910806269598591611889193061230441666330909264172943051739316161841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P02AtanP5 * (q11EdgeS001G011082P02AtanDown ^ 2)) = q11EdgeS001G011082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P02AtanDown ^ 2) 5 q11EdgeS001G011082P02AtanP5 q11EdgeS001G011082P02AtanP6 q11EdgeS001G011082P02AtanP5_exact hBridge19
def q11EdgeS001G011082P02AtanSeries : QI := ⟨((7338275603528962463075559875369861544450721521684323872108888359131976899612976810105851446127676493711559746619226396165975337766598156905449898871047105088773 : Rat) / (45045 * 2 ^ 520)), ((7338275603669581775501291449694289680397132774114837116529767313827694579311521693671721112120065979374626041292924626135246290194689776281703375894276823511803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G011082P02AtanShifted : QI := ⟨((7338275603528962463075559875369861544450721521684323872108888359131976899612976810105851446127676493711559746619226396165975337766598156905449898871047105088773 : Rat) / (45045 * 2 ^ 520)), ((7338275603669581775501291449694289680397132774114837116529767313827694579311521693671721112120065979374626041292924626135246290194689776281703375894276823511803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G011082P02AtanPositive : QI := ⟨((4492308096293494386919633180039054695955948574998855611936714651029643392016453848022184272576017471606260497163435429327159095918738377389035970157016842140010555876360843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4492308096296176487467400697144650979343605941869107584861912886301728689793896377697923592334103829253826682966041750300396166637401874503254851323414848750392130369023905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G011082P02AtanValue : QI := ⟨((52341355221 : Rat) / 34359738368), ((837461683537 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5f6dc8e8475cb6c3 : q11EdgeS001G011082P02AtanSeries.lo = N3.frac (7338275603528962463075559875369861544450721521684323872108888359131976899612976810105851446127676493711559746619226396165975337766598156905449898871047105088773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_325f636606df10f2 : q11EdgeS001G011082P02AtanSeries.hi = N3.frac (7338275603669581775501291449694289680397132774114837116529767313827694579311521693671721112120065979374626041292924626135246290194689776281703375894276823511803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P02AtanSeries_exact : atser q11EdgeS001G011082P02AtanRatio = q11EdgeS001G011082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G011082P02AtanRatio q11EdgeS001G011082P02AtanDown q11EdgeS001G011082P02AtanUp q11EdgeS001G011082P02AtanH0 q11EdgeS001G011082P02AtanP6 q11EdgeS001G011082P02AtanSeries
    q11EdgeS001G011082P02AtanDown_exact q11EdgeS001G011082P02AtanUp_exact q11EdgeS001G011082P02AtanH0_exact q11EdgeS001G011082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P02AtanDown = N3.frac (52224680147) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G011082P02AtanUp = N3.frac (13056170037) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G011082P02AtanH0 = N3.frac (8940776205550271158749295418555492096365049996168518788571237097622919012312018072489230681249131111236342090360662216795373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b014f226d8dea97
  have hBridge7 : q11EdgeS001G011082P02AtanP6 = N3.frac (411632318868803491365861380186514319549003167780838186118025185910806269598591611889193061230441666330909264172943051739316161841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0abecc6ddf3b3089
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (52224680147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52224680147 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G011082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (52224680147 : Int) * (8940776205550271158749295418555492096365049996168518788571237097622919012312018072489230681249131111236342090360662216795373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (466929177600771237394801013795673063502851237399564469243892776547457559434480298799833532430334782705984643391358956143246326274559831 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanH0) = N3.frac (466929177600771237394801013795673063502851237399564469243892776547457559434480298799833532430334782705984643391358956143246326274559831) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (52224680147 : Int) * (411632318868803491365861380186514319549003167780838186118025185910806269598591611889193061230441666330909264172943051739316161841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (21497366191091175193178986735380673541282039730044050065577520925482068300668697012590270028691602283673435381111077368731858576653911670627 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanP6) = N3.frac (21497366191091175193178986735380673541282039730044050065577520925482068300668697012590270028691602283673435381111077368731858576653911670627) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (21497366191091175193178986735380673541282039730044050065577520925482068300668697012590270028691602283673435381111077368731858576653911670627 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (21497366191091175193178986735380673541282039730044050065577520925482068300668697012590270028691602283673435381111077368731858576653911670627 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanP6) / (13 : Rat)) = N3.frac (21497366191091175193178986735380673541282039730044050065577520925482068300668697012590270028691602283673435381111077368731858576653911670627) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((466929177600771237394801013795673063502851237399564469243892776547457559434480298799833532430334782705984643391358956143246326274559831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (21497366191091175193178986735380673541282039730044050065577520925482068300668697012590270028691602283673435381111077368731858576653911670627 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7338275603528962463075559875369861544450721521684323872108888359131976899612976810105851446127676493711559746619226396165975337766598156905449898871047105088773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanH0) - ((q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanP6) / (13 : Rat))) = N3.frac (7338275603528962463075559875369861544450721521684323872108888359131976899612976810105851446127676493711559746619226396165975337766598156905449898871047105088773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((466929177600771237394801013795673063502851237399564469243892776547457559434480298799833532430334782705984643391358956143246326274559831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (21497366191091175193178986735380673541282039730044050065577520925482068300668697012590270028691602283673435381111077368731858576653911670627 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7338275603528962612052307579631705633181099597872391513193423688337243854065196823696584769761746790962131045452030222022882528866364322217229835082654982533883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanH0) + ((q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanP6) / (13 : Rat))) = N3.frac (7338275603528962612052307579631705633181099597872391513193423688337243854065196823696584769761746790962131045452030222022882528866364322217229835082654982533883) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13056170037 : Int) * 1099511627776 - (52224680147 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G011082P02AtanUp - q11EdgeS001G011082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7338275603528962612052307579631705633181099597872391513193423688337243854065196823696584769761746790962131045452030222022882528866364322217229835082654982533883 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7338275603669581775501291449694289680397132774114837116529767313827694579311521693671721112120065979374626041292924626135246290194689776281703375894276823511803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanH0) + ((q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G011082P02AtanUp - q11EdgeS001G011082P02AtanDown)) = N3.frac (7338275603669581775501291449694289680397132774114837116529767313827694579311521693671721112120065979374626041292924626135246290194689776281703375894276823511803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G011082P02AtanSeries.lo = N3.frac (7338275603528962463075559875369861544450721521684323872108888359131976899612976810105851446127676493711559746619226396165975337766598156905449898871047105088773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f6dc8e8475cb6c3
  have hBridge52 : q11EdgeS001G011082P02AtanSeries.hi = N3.frac (7338275603669581775501291449694289680397132774114837116529767313827694579311521693671721112120065979374626041292924626135246290194689776281703375894276823511803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_325f636606df10f2
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7338275603528962463075559875369861544450721521684323872108888359131976899612976810105851446127676493711559746619226396165975337766598156905449898871047105088773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7338275603528962463075559875369861544450721521684323872108888359131976899612976810105851446127676493711559746619226396165975337766598156905449898871047105088773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanH0) - ((q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanP6) / (13 : Rat))) = q11EdgeS001G011082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7338275603669581775501291449694289680397132774114837116529767313827694579311521693671721112120065979374626041292924626135246290194689776281703375894276823511803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7338275603669581775501291449694289680397132774114837116529767313827694579311521693671721112120065979374626041292924626135246290194689776281703375894276823511803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanH0) + ((q11EdgeS001G011082P02AtanDown * q11EdgeS001G011082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G011082P02AtanUp - q11EdgeS001G011082P02AtanDown)) = q11EdgeS001G011082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7c28813886281003 : q11EdgeS001G011082P02AtanShifted.lo = N3.frac (7338275603528962463075559875369861544450721521684323872108888359131976899612976810105851446127676493711559746619226396165975337766598156905449898871047105088773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ecb5a8470bafcf75 : q11EdgeS001G011082P02AtanShifted.hi = N3.frac (7338275603669581775501291449694289680397132774114837116529767313827694579311521693671721112120065979374626041292924626135246290194689776281703375894276823511803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P02AtanShifted_exact : atanS q11EdgeS001G011082P02AtanReduced = q11EdgeS001G011082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G011082P02AtanReduced q11EdgeS001G011082P02AtanRatio q11EdgeS001G011082P02AtanIndex q11EdgeS001G011082P02AtanSeries q11EdgeS001G011082P02AtanShifted
    q11EdgeS001G011082P02AtanIndex_exact q11EdgeS001G011082P02AtanRatio_exact q11EdgeS001G011082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P02AtanSeries.lo = N3.frac (7338275603528962463075559875369861544450721521684323872108888359131976899612976810105851446127676493711559746619226396165975337766598156905449898871047105088773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f6dc8e8475cb6c3
  have hBridge5 : q11EdgeS001G011082P02AtanSeries.hi = N3.frac (7338275603669581775501291449694289680397132774114837116529767313827694579311521693671721112120065979374626041292924626135246290194689776281703375894276823511803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_325f636606df10f2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7338275603528962463075559875369861544450721521684323872108888359131976899612976810105851446127676493711559746619226396165975337766598156905449898871047105088773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7338275603528962463075559875369861544450721521684323872108888359131976899612976810105851446127676493711559746619226396165975337766598156905449898871047105088773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G011082P02AtanSeries.lo) = N3.frac (7338275603528962463075559875369861544450721521684323872108888359131976899612976810105851446127676493711559746619226396165975337766598156905449898871047105088773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7338275603669581775501291449694289680397132774114837116529767313827694579311521693671721112120065979374626041292924626135246290194689776281703375894276823511803 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7338275603669581775501291449694289680397132774114837116529767313827694579311521693671721112120065979374626041292924626135246290194689776281703375894276823511803 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G011082P02AtanSeries.hi) = N3.frac (7338275603669581775501291449694289680397132774114837116529767313827694579311521693671721112120065979374626041292924626135246290194689776281703375894276823511803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G011082P02AtanShifted.lo = N3.frac (7338275603528962463075559875369861544450721521684323872108888359131976899612976810105851446127676493711559746619226396165975337766598156905449898871047105088773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c28813886281003
  have hBridge17 : q11EdgeS001G011082P02AtanShifted.hi = N3.frac (7338275603669581775501291449694289680397132774114837116529767313827694579311521693671721112120065979374626041292924626135246290194689776281703375894276823511803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecb5a8470bafcf75
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (7338275603528962463075559875369861544450721521684323872108888359131976899612976810105851446127676493711559746619226396165975337766598156905449898871047105088773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7338275603528962463075559875369861544450721521684323872108888359131976899612976810105851446127676493711559746619226396165975337766598156905449898871047105088773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G011082P02AtanSeries.lo) = q11EdgeS001G011082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (7338275603669581775501291449694289680397132774114837116529767313827694579311521693671721112120065979374626041292924626135246290194689776281703375894276823511803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7338275603669581775501291449694289680397132774114837116529767313827694579311521693671721112120065979374626041292924626135246290194689776281703375894276823511803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G011082P02AtanSeries.hi) = q11EdgeS001G011082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G011082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e563d032518afeaa : q11EdgeS001G011082P02AtanPositive.lo = N3.frac (4492308096293494386919633180039054695955948574998855611936714651029643392016453848022184272576017471606260497163435429327159095918738377389035970157016842140010555876360843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c80757324cfd056c : q11EdgeS001G011082P02AtanPositive.hi = N3.frac (4492308096296176487467400697144650979343605941869107584861912886301728689793896377697923592334103829253826682966041750300396166637401874503254851323414848750392130369023905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P02AtanPositive_exact : atanP q11EdgeS001G011082P02AtanMagnitude = q11EdgeS001G011082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G011082P02AtanMagnitude q11EdgeS001G011082P02AtanReduced q11EdgeS001G011082P02AtanShifted q11EdgeS001G011082P02AtanPositive
    q11EdgeS001G011082P02AtanReduced_exact q11EdgeS001G011082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P02AtanMagnitude = N3.frac (9526922345214555402029) (452510423450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt7 : (1 : Int) * 452510423450000000000 < (9526922345214555402029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9074411921764555402028 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G011082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G011082P02AtanShifted.lo = N3.frac (7338275603528962463075559875369861544450721521684323872108888359131976899612976810105851446127676493711559746619226396165975337766598156905449898871047105088773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c28813886281003
  have hBridge24 : q11EdgeS001G011082P02AtanShifted.hi = N3.frac (7338275603669581775501291449694289680397132774114837116529767313827694579311521693671721112120065979374626041292924626135246290194689776281703375894276823511803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecb5a8470bafcf75
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7338275603669581775501291449694289680397132774114837116529767313827694579311521693671721112120065979374626041292924626135246290194689776281703375894276823511803 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4492308096293494386919633180039054695955948574998855611936714651029643392016453848022184272576017471606260497163435429327159095918738377389035970157016842140010555876360843057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082P02AtanShifted.hi) = N3.frac (4492308096293494386919633180039054695955948574998855611936714651029643392016453848022184272576017471606260497163435429327159095918738377389035970157016842140010555876360843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7338275603528962463075559875369861544450721521684323872108888359131976899612976810105851446127676493711559746619226396165975337766598156905449898871047105088773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4492308096296176487467400697144650979343605941869107584861912886301728689793896377697923592334103829253826682966041750300396166637401874503254851323414848750392130369023905999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082P02AtanShifted.lo) = N3.frac (4492308096296176487467400697144650979343605941869107584861912886301728689793896377697923592334103829253826682966041750300396166637401874503254851323414848750392130369023905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G011082P02AtanPositive.lo = N3.frac (4492308096293494386919633180039054695955948574998855611936714651029643392016453848022184272576017471606260497163435429327159095918738377389035970157016842140010555876360843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e563d032518afeaa
  have hBridge46 : q11EdgeS001G011082P02AtanPositive.hi = N3.frac (4492308096296176487467400697144650979343605941869107584861912886301728689793896377697923592334103829253826682966041750300396166637401874503254851323414848750392130369023905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c80757324cfd056c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4492308096293494386919633180039054695955948574998855611936714651029643392016453848022184272576017471606260497163435429327159095918738377389035970157016842140010555876360843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4492308096293494386919633180039054695955948574998855611936714651029643392016453848022184272576017471606260497163435429327159095918738377389035970157016842140010555876360843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082P02AtanShifted.hi) = q11EdgeS001G011082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4492308096296176487467400697144650979343605941869107584861912886301728689793896377697923592334103829253826682966041750300396166637401874503254851323414848750392130369023905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4492308096296176487467400697144650979343605941869107584861912886301728689793896377697923592334103829253826682966041750300396166637401874503254851323414848750392130369023905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082P02AtanShifted.lo) = q11EdgeS001G011082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G011082P02AtanValue_exact : atanI q11EdgeS001G011082P02AtanArgument = q11EdgeS001G011082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G011082P02AtanArgument q11EdgeS001G011082P02AtanMagnitude q11EdgeS001G011082P02AtanPositive q11EdgeS001G011082P02AtanValue
    q11EdgeS001G011082P02AtanMagnitude_exact q11EdgeS001G011082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P02AtanArgument = N3.frac (9526922345214555402029) (452510423450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt7 : (0 : Int) * 452510423450000000000 ≤ (9526922345214555402029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9526922345214555402029 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G011082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082P02AtanPositive.lo = N3.frac (4492308096293494386919633180039054695955948574998855611936714651029643392016453848022184272576017471606260497163435429327159095918738377389035970157016842140010555876360843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e563d032518afeaa
  have hBridge10 : q11EdgeS001G011082P02AtanPositive.hi = N3.frac (4492308096296176487467400697144650979343605941869107584861912886301728689793896377697923592334103829253826682966041750300396166637401874503254851323414848750392130369023905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c80757324cfd056c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1674923367072 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4492308096293494386919633180039054695955948574998855611936714651029643392016453848022184272576017471606260497163435429327159095918738377389035970157016842140010555876360843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2776259534603206610078149023198341077167117255324550738459432772421204933135200391969268200506791575923592018144652144002935327526800845807928080123988424640112748749737951232 rfl
  have hInt13 : (4492308096293494386919633180039054695955948574998855611936714651029643392016453848022184272576017471606260497163435429327159095918738377389035970157016842140010555876360843057 : Int) * 1099511627776 < ((1674923367072 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 172738064050427600616733574673642999064855563955646330386064421096602004045770914525069825669615479253641795585866723969268498895387304793815590381280413759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G011082P02AtanPositive.lo) = N3.frac (1674923367072) 1099511627776 := root129_rdn_cert (1674923367072 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1674923367074 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4492308096296176487467400697144650979343605941869107584861912886301728689793896377697923592334103829253826682966041750300396166637401874503254851323414848750392130369023905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2776262675084336374975360051985296075803905778304545621107059592096908774017554008935419810184787597265695201004753433854459356352093321225966172480972777145878453218101428223 rfl
  have hInt17 : (4492308096296176487467400697144650979343605941869107584861912886301728689793896377697923592334103829253826682966041750300396166637401874503254851323414848750392130369023905999 : Int) * 1099511627776 ≤ (1674923367074 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 172734923569297835719522545886688000428067040975651447738437601420898163163417297558918215991619457911538612725765434117744470070094829375777498024296061254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G011082P02AtanPositive.hi) = N3.frac (1674923367074) 1099511627776 := root129_rup_cert (1674923367074 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G011082P02AtanValue.lo = N3.frac (52341355221) (34359738368) := rfl
  have hBridge20 : q11EdgeS001G011082P02AtanValue.hi = N3.frac (837461683537) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1674923367072 : Int) * 34359738368 = (52341355221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G011082P02AtanPositive.lo) = q11EdgeS001G011082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1674923367074 : Int) * 549755813888 = (837461683537 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G011082P02AtanPositive.hi) = q11EdgeS001G011082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G011082P02 : EV := ⟨⟨((-592783804953 : Rat) / 1099511627776), ((-296391902475 : Rat) / 549755813888)⟩, ⟨((1416720547065 : Rat) / 2199023255552), ((1416720547067 : Rat) / 2199023255552)⟩, ⟨((52341355221 : Rat) / 34359738368), ((837461683537 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G011082P02AtU_exact : edge q11EdgeS001G011082P02U q11EdgeS001G011082Y = q11EdgeS001G011082P02 := by
  refine q11Edge082_exact q11EdgeS001G011082P02U q11EdgeS001G011082Y q11EdgeS001G011082P02LogArgument q11EdgeS001G011082P02AtanArgument q11EdgeS001G011082P02LogValue q11EdgeS001G011082P02AtanValue q11EdgeS001G011082P02
    q11EdgeS001G011082P02LogArgument_exact q11EdgeS001G011082P02AtanArgument_exact q11EdgeS001G011082P02LogValue_exact q11EdgeS001G011082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P02U = N3.frac (9526922345214555402029) (5007809373708773605000) := rfl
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
  have hInt18 : (0 : Int) * 5007809373708773605000 ≤ (9526922345214555402029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9526922345214555402029 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G011082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001561874741754721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001561874741754720 rfl
  have hInt22 : (0 : Int) * 1001561874741754721 ≤ (90502084690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90502084690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G011082P02LogValue.lo = N3.frac (1416720547065) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G011082P02LogValue.hi = N3.frac (1416720547067) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1416720547065 : Int) * (2199023255552 : Int) = (1416720547065 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P02LogValue.lo) = N3.frac (1416720547065) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1416720547067 : Int) * (2199023255552 : Int) = (1416720547067 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P02LogValue.hi) = N3.frac (1416720547067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G011082P02AtanValue.lo = N3.frac (52341355221) (34359738368) := rfl
  have hBridge37 : q11EdgeS001G011082P02AtanValue.hi = N3.frac (837461683537) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1416720547065 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-782302708487 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P02LogValue.lo) - (1 : Rat)) = N3.frac (-782302708487) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9526922345214555402029 : Int) * (-782302708487 : Int) * (11012289272156889529212427304960000 : Int) = (-7452937154206668714142803875320123 : Int) * 5007809373708773605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7452937154206668714142803875320123) (11012289272156889529212427304960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268854718558517810771787776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (90502084690000000 : Int) * (52341355221 : Int) * (268854718558517810771787776 : Int) = (37007826273439966144453125 : Int) * 1001561874741754721 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS001G011082Y * q11EdgeS001G011082P02AtanValue.lo) = N3.frac (37007826273439966144453125) (268854718558517810771787776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268854718558517810771787776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7452937154206668714142803875320123 : Int) * 268854718558517810771787776 + (37007826273439966144453125 : Int) * 11012289272156889529212427304960000) * (11012289272156889529212427304960000 : Int) = (-5937096590046567700866003875320123 : Int) * 11012289272156889529212427304960000 * 268854718558517810771787776 := rfl
  have hBridge57 : ((q11EdgeS001G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P02AtanValue.lo)) = N3.frac (-5937096590046567700866003875320123) (11012289272156889529212427304960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1416720547067 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-782302708485 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P02LogValue.hi) - (1 : Rat)) = N3.frac (-782302708485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2202457854431377905842485460992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9526922345214555402029 : Int) * (-782302708485 : Int) * (2202457854431377905842485460992000 : Int) = (-1490587430837522973890474952903213 : Int) * 5007809373708773605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1490587430837522973890474952903213) (2202457854431377905842485460992000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4301675496936284972348604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (90502084690000000 : Int) * (837461683537 : Int) * (4301675496936284972348604416 : Int) = (592125220375746505847890625 : Int) * 1001561874741754721 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G011082Y * q11EdgeS001G011082P02AtanValue.hi) = N3.frac (592125220375746505847890625) (4301675496936284972348604416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2202457854431377905842485460992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4301675496936284972348604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2202457854431377905842485460992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1490587430837522973890474952903213 : Int) * 4301675496936284972348604416 + (592125220375746505847890625 : Int) * 2202457854431377905842485460992000) * (2202457854431377905842485460992000 : Int) = (-1187419318005140762896354952903213 : Int) * 2202457854431377905842485460992000 * 4301675496936284972348604416 := rfl
  have hBridge77 : ((q11EdgeS001G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P02AtanValue.hi)) = N3.frac (-1187419318005140762896354952903213) (2202457854431377905842485460992000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11012289272156889529212427304960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-592783804953 : Int) * 11012289272156889529212427304960000 ≤ (-5937096590046567700866003875320123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6823323878861737433547496648343552 rfl
  have hInt80 : (-5937096590046567700866003875320123 : Int) * 1099511627776 < ((-592783804953 : Int)+1) * 11012289272156889529212427304960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4188965393295152095664930656616447 rfl
  have hBridge81 : (rdn ((q11EdgeS001G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P02AtanValue.lo))) = N3.frac (-592783804953) 1099511627776 := root129_rdn_cert (-592783804953 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2202457854431377905842485460992000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-592783804950 : Int)-1) * 2202457854431377905842485460992000 < (-1187419318005140762896354952903213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1547766202921046194043504360947711 rfl
  have hInt84 : (-1187419318005140762896354952903213 : Int) * 1099511627776 ≤ (-592783804950 : Int) * 2202457854431377905842485460992000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 654691651510331711798981100044288 rfl
  have hBridge85 : (rup ((q11EdgeS001G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P02AtanValue.hi))) = N3.frac (-592783804950) 1099511627776 := root129_rup_cert (-592783804950 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G011082P02.g.lo = N3.frac (-592783804953) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-592783804953 : Int) * 1099511627776 = (-592783804953 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P02AtanValue.lo))) = q11EdgeS001G011082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G011082P02.g.hi = N3.frac (-296391902475) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-592783804950 : Int) * 549755813888 = (-296391902475 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P02AtanValue.hi))) = q11EdgeS001G011082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G011082P02.l.lo = N3.frac (1416720547065) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1416720547065 : Int) * 2199023255552 = (1416720547065 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P02LogValue.lo) = q11EdgeS001G011082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G011082P02.l.hi = N3.frac (1416720547067) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1416720547067 : Int) * 2199023255552 = (1416720547067 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P02LogValue.hi) = q11EdgeS001G011082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G011082P02.a.lo = N3.frac (52341355221) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (52341355221 : Int) * 34359738368 = (52341355221 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS001G011082P02AtanValue.lo = q11EdgeS001G011082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G011082P02.a.hi = N3.frac (837461683537) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (837461683537 : Int) * 549755813888 = (837461683537 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G011082P02AtanValue.hi = q11EdgeS001G011082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G011082P02_exact : edge (q11EdgeS001G011082X - pinnedEdge 2) q11EdgeS001G011082Y = q11EdgeS001G011082P02 := by
  rw [q11EdgeS001G011082P02U_exact]
  exact q11EdgeS001G011082P02AtU_exact

end Li2Lean.P0.Q11Data
end
