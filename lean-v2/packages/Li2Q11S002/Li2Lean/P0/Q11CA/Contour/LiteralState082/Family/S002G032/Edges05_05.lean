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
def q11EdgeS002G032082P05U : Rat := ((3809322459837293803333 : Rat) / 2518706145301118022500)
def q11EdgeS002G032082P05LogArgument : Rat := ((14756179844454833415817537824793840481908889 : Rat) / 6343880646377616652372668588474310506250000)
def q11EdgeS002G032082P05AtanArgument : Rat := ((3809322459837293803333 : Rat) / 495219387175000000000)
theorem q11EdgeS002G032082P05U_exact : q11EdgeS002G032082X - pinnedEdge 5 = q11EdgeS002G032082P05U := by
  have hBridge1 : q11EdgeS002G032082X = N3.frac (12026380673951544146041) (5037412290602236045000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2518706145301118022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026380673951544146041 : Int) * 32 - (28 : Int) * 5037412290602236045000) * (2518706145301118022500 : Int) = (3809322459837293803333 : Int) * 5037412290602236045000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G032082X - pinnedEdge 5) = N3.frac (3809322459837293803333) (2518706145301118022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G032082P05U = N3.frac (3809322459837293803333) (2518706145301118022500) := rfl
  have hInt9 : (2518706145301118022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2518706145301118022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3809322459837293803333 : Int) * 2518706145301118022500 = (3809322459837293803333 : Int) * 2518706145301118022500 := rfl
  have hBridge12 : (q11EdgeS002G032082X - pinnedEdge 5) = q11EdgeS002G032082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G032082P05LogArgument_exact : q11EdgeS002G032082P05U ^ 2 + q11EdgeS002G032082Y ^ 2 = q11EdgeS002G032082P05LogArgument := by
  have hBridge1 : q11EdgeS002G032082P05U = N3.frac (3809322459837293803333) (2518706145301118022500) := rfl
  have hInt2 : (2518706145301118022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2518706145301118022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6343880646377616652372668588474310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3809322459837293803333 : Int) * (3809322459837293803333 : Int) * (6343880646377616652372668588474310506250000 : Int) = (14510937603020850861336912824793840481908889 : Int) * 2518706145301118022500 * 2518706145301118022500 := rfl
  have hBridge6 : (q11EdgeS002G032082P05U * q11EdgeS002G032082P05U) = N3.frac (14510937603020850861336912824793840481908889) (6343880646377616652372668588474310506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P05U ^ 2) = (q11EdgeS002G032082P05U * q11EdgeS002G032082P05U) := pow_two q11EdgeS002G032082P05U
  have hBridge8 : (q11EdgeS002G032082P05U ^ 2) = N3.frac (14510937603020850861336912824793840481908889) (6343880646377616652372668588474310506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14510937603020850861336912824793840481908889 : Int) * 1015020903420418664379626974155889681 + (39238758629437208716900000000000000 : Int) * 6343880646377616652372668588474310506250000) * (6343880646377616652372668588474310506250000 : Int) = (14756179844454833415817537824793840481908889 : Int) * 6343880646377616652372668588474310506250000 * 1015020903420418664379626974155889681 := rfl
  have hBridge21 : ((q11EdgeS002G032082P05U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = N3.frac (14756179844454833415817537824793840481908889) (6343880646377616652372668588474310506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G032082P05LogArgument = N3.frac (14756179844454833415817537824793840481908889) (6343880646377616652372668588474310506250000) := rfl
  have hInt23 : (6343880646377616652372668588474310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6343880646377616652372668588474310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14756179844454833415817537824793840481908889 : Int) * 6343880646377616652372668588474310506250000 = (14756179844454833415817537824793840481908889 : Int) * 6343880646377616652372668588474310506250000 := rfl
  have hBridge26 : ((q11EdgeS002G032082P05U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = q11EdgeS002G032082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G032082P05AtanArgument_exact : q11EdgeS002G032082P05U / q11EdgeS002G032082Y = q11EdgeS002G032082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G032082P05U = N3.frac (3809322459837293803333) (2518706145301118022500) := rfl
  have hBridge2 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt3 : (2518706145301118022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (495219387175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (198087754870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3809322459837293803333 : Int) * 1007482458120447209 * (495219387175000000000 : Int) = (3809322459837293803333 : Int) * 2518706145301118022500 * (198087754870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G032082P05U / q11EdgeS002G032082Y) = N3.frac (3809322459837293803333) (495219387175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G032082P05AtanArgument = N3.frac (3809322459837293803333) (495219387175000000000) := rfl
  have hInt10 : (495219387175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (495219387175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3809322459837293803333 : Int) * 495219387175000000000 = (3809322459837293803333 : Int) * 495219387175000000000 := rfl
  have hBridge13 : (q11EdgeS002G032082P05U / q11EdgeS002G032082Y) = q11EdgeS002G032082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G032082P05LogK : Int := 1
def q11EdgeS002G032082P05LogDown : Rat := ((639379593695 : Rat) / 549755813888)
def q11EdgeS002G032082P05LogUp : Rat := ((1278759187391 : Rat) / 1099511627776)
def q11EdgeS002G032082P05LogY : Rat := ((89623779807 : Rat) / 1189135407583)
theorem q11EdgeS002G032082P05LogK_exact : logRed q11EdgeS002G032082P05LogArgument = q11EdgeS002G032082P05LogK := by
  have hBridge1 : q11EdgeS002G032082P05LogArgument = N3.frac (14756179844454833415817537824793840481908889) (6343880646377616652372668588474310506250000) := rfl
  have hInt2 : (6343880646377616652372668588474310506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2117499589297101738649480557414689115869991 : Int) * 14756179844454833415817537824793840481908889 + (4925408673643473846616959301845258448303861 : Int) * 6343880646377616652372668588474310506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G032082P05LogArgument.num = (14756179844454833415817537824793840481908889 : Int) ∧ q11EdgeS002G032082P05LogArgument.den = (6343880646377616652372668588474310506250000 : Nat) := N3.canonical hInt2 (-2117499589297101738649480557414689115869991) (4925408673643473846616959301845258448303861) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14756179844454833415817537824793840481908889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14756179844454833415817537824793840481908889 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14756179844454833415817537824793840481908889 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6343880646377616652372668588474310506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6343880646377616652372668588474310506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6343880646377616652372668588474310506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6343880646377616652372668588474310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12687761292755233304745337176948621012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14756179844454833415817537824793840481908889 : Int) * 1 * (12687761292755233304745337176948621012500000 : Int) = (14756179844454833415817537824793840481908889 : Int) * 6343880646377616652372668588474310506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G032082P05LogArgument / pow2z (1 : Int)) = N3.frac (14756179844454833415817537824793840481908889) (12687761292755233304745337176948621012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12687761292755233304745337176948621012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12687761292755233304745337176948621012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14756179844454833415817537824793840481908889 : Int) * 3 ≤ (4 : Int) * 12687761292755233304745337176948621012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6482505637656432971528735233412962604273333 rfl
  have hBridge42 : (q11EdgeS002G032082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12687761292755233304745337176948621012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12687761292755233304745337176948621012499999 rfl
  have hInt45 : (2 : Int) * 12687761292755233304745337176948621012500000 ≤ (14756179844454833415817537824793840481908889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18893016947854033637961939120484279420726667 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G032082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G032082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G032082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14756179844454833415817537824793840481908889 : Int) - (Nat.log2 6343880646377616652372668588474310506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G032082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G032082P05LogDown_exact : rdn (q11EdgeS002G032082P05LogArgument / pow2z q11EdgeS002G032082P05LogK) = q11EdgeS002G032082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G032082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G032082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P05LogArgument = N3.frac (14756179844454833415817537824793840481908889) (6343880646377616652372668588474310506250000) := rfl
  have hInt10 : (6343880646377616652372668588474310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12687761292755233304745337176948621012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14756179844454833415817537824793840481908889 : Int) * 1 * (12687761292755233304745337176948621012500000 : Int) = (14756179844454833415817537824793840481908889 : Int) * 6343880646377616652372668588474310506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P05LogArgument / pow2z q11EdgeS002G032082P05LogK) = N3.frac (14756179844454833415817537824793840481908889) (12687761292755233304745337176948621012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12687761292755233304745337176948621012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1278759187390 : Int) * 12687761292755233304745337176948621012500000 ≤ (14756179844454833415817537824793840481908889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9958341390447680261150594156547791738700864 rfl
  have hInt18 : (14756179844454833415817537824793840481908889 : Int) * 1099511627776 < ((1278759187390 : Int)+1) * 12687761292755233304745337176948621012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2729419902307553043594743020400829273799135 rfl
  have hBridge19 : (rdn (q11EdgeS002G032082P05LogArgument / pow2z q11EdgeS002G032082P05LogK)) = N3.frac (1278759187390) 1099511627776 := root129_rdn_cert (1278759187390 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082P05LogDown = N3.frac (639379593695) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278759187390 : Int) * 549755813888 = (639379593695 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G032082P05LogArgument / pow2z q11EdgeS002G032082P05LogK)) = q11EdgeS002G032082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082P05LogUp_exact : rup (q11EdgeS002G032082P05LogArgument / pow2z q11EdgeS002G032082P05LogK) = q11EdgeS002G032082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G032082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G032082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P05LogArgument = N3.frac (14756179844454833415817537824793840481908889) (6343880646377616652372668588474310506250000) := rfl
  have hInt10 : (6343880646377616652372668588474310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12687761292755233304745337176948621012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14756179844454833415817537824793840481908889 : Int) * 1 * (12687761292755233304745337176948621012500000 : Int) = (14756179844454833415817537824793840481908889 : Int) * 6343880646377616652372668588474310506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P05LogArgument / pow2z q11EdgeS002G032082P05LogK) = N3.frac (14756179844454833415817537824793840481908889) (12687761292755233304745337176948621012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12687761292755233304745337176948621012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1278759187391 : Int)-1) * 12687761292755233304745337176948621012500000 < (14756179844454833415817537824793840481908889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9958341390447680261150594156547791738700863 rfl
  have hInt18 : (14756179844454833415817537824793840481908889 : Int) * 1099511627776 ≤ (1278759187391 : Int) * 12687761292755233304745337176948621012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2729419902307553043594743020400829273799136 rfl
  have hBridge19 : (rup (q11EdgeS002G032082P05LogArgument / pow2z q11EdgeS002G032082P05LogK)) = N3.frac (1278759187391) 1099511627776 := root129_rup_cert (1278759187391 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082P05LogUp = N3.frac (1278759187391) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278759187391 : Int) * 1099511627776 = (1278759187391 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G032082P05LogArgument / pow2z q11EdgeS002G032082P05LogK)) = q11EdgeS002G032082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082P05LogY_exact : logCoordinate q11EdgeS002G032082P05LogDown = q11EdgeS002G032082P05LogY := by
  have hBridge1 : q11EdgeS002G032082P05LogDown = N3.frac (639379593695) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((639379593695 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (89623779807 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G032082P05LogDown - (1 : Rat)) = N3.frac (89623779807) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((639379593695 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1189135407583 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G032082P05LogDown + (1 : Rat)) = N3.frac (1189135407583) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89623779807 : Int) * 549755813888 * (1189135407583 : Int) = (89623779807 : Int) * 549755813888 * (1189135407583 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G032082P05LogDown - (1 : Rat)) / (q11EdgeS002G032082P05LogDown + (1 : Rat))) = N3.frac (89623779807) (1189135407583) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G032082P05LogDown = ((q11EdgeS002G032082P05LogDown - (1 : Rat)) / (q11EdgeS002G032082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G032082P05LogDown = N3.frac (89623779807) (1189135407583) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G032082P05LogY = N3.frac (89623779807) (1189135407583) := rfl
  have hInt23 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89623779807 : Int) * 1189135407583 = (89623779807 : Int) * 1189135407583 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G032082P05LogDown = q11EdgeS002G032082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G032082P05LogH0 : Rat := ((2180711432895191326636126560986924274377848697157654074890908955266982179871368065973267237953070011089817794909105278754828 : Rat) / 2176576007739235965656355595496122773697414212184640311658941382869028910233175801785728992517324016889443991683807791452865)
def q11EdgeS002G032082P05LogH1 : Rat := ((1544524878258537922361545661831749150691356127106856839878690314863026389238133939767008919883411361 : Rat) / 4617771837274111843889582728091565179930880052507255503735951091624541297944674800318316702588692355)
def q11EdgeS002G032082P05LogH2 : Rat := ((218597380641676921814044230629582208500192240240112986183306927526220147808 : Rat) / 1088550532033441598350901207605328152142372225120587674040944753932209472065)
def q11EdgeS002G032082P05LogH3 : Rat := ((22092321475970322033478675936553027438510083814071 : Rat) / 153962859475936947360739385013447157608306988160717)
def q11EdgeS002G032082P05LogH4 : Rat := ((15626764990405505461536020 : Rat) / 139990258739191165856287011)
def q11EdgeS002G032082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082P05LogP1 : Rat := ((8032421906893620957249 : Rat) / 1414043017567587533901889)
def q11EdgeS002G032082P05LogP2 : Rat := ((64519801690344553942133672608422619085648001 : Rat) / 1999517655531648667022589415759053994913077768321)
def q11EdgeS002G032082P05LogP3 : Rat := ((518250268525955670720634516814529414719307285044770369771083309249 : Rat) / 2827403979307640515197145993780073122447720065248279672833622737486258369)
def q11EdgeS002G032082P05LogP4 : Rat := ((4162804810161387960136063301752664668445193039311934795592856778218867168404818075296001 : Rat) / 3998070854782780817220417946399623532407688357149138964273550728679256535017034459150057751159041)
def q11EdgeS002G032082P05LogP5 : Rat := ((33437404551262473665658730836716044216690071269820398827646217902833772126617553956214647483387616172641661249 : Rat) / 5653444175946067443263261287002916295317958992687377432880367228231243922683573511131763616928114329582971406970929328449)
def q11EdgeS002G032082P05LogP6 : Rat := ((268583340827225158890806550501553271696266565428921800099333136865439541314299802799549012282509899550866688094207155564388968944001 : Rat) / 7994213262204680474634683791106141409791519391040733092930481790800302594863256234721502688404454238376937847515535503179233170146319107422540161)
theorem q11EdgeS002G032082P05LogH6_exact : hsum (q11EdgeS002G032082P05LogY ^ 2) 6 0 = q11EdgeS002G032082P05LogH6 := by
  have hBridge1 : q11EdgeS002G032082P05LogY = N3.frac (89623779807) (1189135407583) := rfl
  have hInt2 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89623779807 : Int) * (89623779807 : Int) * (1414043017567587533901889 : Int) = (8032421906893620957249 : Int) * 1189135407583 * 1189135407583 := rfl
  have hBridge6 : (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) = N3.frac (8032421906893620957249) (1414043017567587533901889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P05LogY ^ 2) = (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) := pow_two q11EdgeS002G032082P05LogY
  have hBridge8 : (q11EdgeS002G032082P05LogY ^ 2) = N3.frac (8032421906893620957249) (1414043017567587533901889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G032082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G032082P05LogH5_exact : hsum (q11EdgeS002G032082P05LogY ^ 2) 5 1 = q11EdgeS002G032082P05LogH5 := by
  have hBridge1 : q11EdgeS002G032082P05LogY = N3.frac (89623779807) (1189135407583) := rfl
  have hInt2 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89623779807 : Int) * (89623779807 : Int) * (1414043017567587533901889 : Int) = (8032421906893620957249 : Int) * 1189135407583 * 1189135407583 := rfl
  have hBridge6 : (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) = N3.frac (8032421906893620957249) (1414043017567587533901889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P05LogY ^ 2) = (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) := pow_two q11EdgeS002G032082P05LogY
  have hBridge8 : (q11EdgeS002G032082P05LogY ^ 2) = N3.frac (8032421906893620957249) (1414043017567587533901889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8032421906893620957249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1414043017567587533901889 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G032082P05LogY ^ 2) * q11EdgeS002G032082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082P05LogY ^ 2) * q11EdgeS002G032082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082P05LogY ^ 2) * q11EdgeS002G032082P05LogH6)) = q11EdgeS002G032082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P05LogY ^ 2) 5 0 q11EdgeS002G032082P05LogH6 q11EdgeS002G032082P05LogH5 q11EdgeS002G032082P05LogH6_exact hBridge32
theorem q11EdgeS002G032082P05LogH4_exact : hsum (q11EdgeS002G032082P05LogY ^ 2) 4 2 = q11EdgeS002G032082P05LogH4 := by
  have hBridge1 : q11EdgeS002G032082P05LogY = N3.frac (89623779807) (1189135407583) := rfl
  have hInt2 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89623779807 : Int) * (89623779807 : Int) * (1414043017567587533901889 : Int) = (8032421906893620957249 : Int) * 1189135407583 * 1189135407583 := rfl
  have hBridge6 : (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) = N3.frac (8032421906893620957249) (1414043017567587533901889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P05LogY ^ 2) = (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) := pow_two q11EdgeS002G032082P05LogY
  have hBridge8 : (q11EdgeS002G032082P05LogY ^ 2) = N3.frac (8032421906893620957249) (1414043017567587533901889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P05LogH4 = N3.frac (15626764990405505461536020) (139990258739191165856287011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15554473193243462872920779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8032421906893620957249 : Int) * (1 : Int) * (15554473193243462872920779 : Int) = (8032421906893620957249 : Int) * 1414043017567587533901889 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G032082P05LogY ^ 2) * q11EdgeS002G032082P05LogH5) = N3.frac (8032421906893620957249) (15554473193243462872920779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15554473193243462872920779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139990258739191165856287011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15554473193243462872920779 + (8032421906893620957249 : Int) * 9) * (139990258739191165856287011 : Int) = (15626764990405505461536020 : Int) * 9 * 15554473193243462872920779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082P05LogY ^ 2) * q11EdgeS002G032082P05LogH5)) = N3.frac (15626764990405505461536020) (139990258739191165856287011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139990258739191165856287011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139990258739191165856287011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15626764990405505461536020 : Int) * 139990258739191165856287011 = (15626764990405505461536020 : Int) * 139990258739191165856287011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082P05LogY ^ 2) * q11EdgeS002G032082P05LogH5)) = q11EdgeS002G032082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P05LogY ^ 2) 4 1 q11EdgeS002G032082P05LogH5 q11EdgeS002G032082P05LogH4 q11EdgeS002G032082P05LogH5_exact hBridge32
theorem q11EdgeS002G032082P05LogH3_exact : hsum (q11EdgeS002G032082P05LogY ^ 2) 3 3 = q11EdgeS002G032082P05LogH3 := by
  have hBridge1 : q11EdgeS002G032082P05LogY = N3.frac (89623779807) (1189135407583) := rfl
  have hInt2 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89623779807 : Int) * (89623779807 : Int) * (1414043017567587533901889 : Int) = (8032421906893620957249 : Int) * 1189135407583 * 1189135407583 := rfl
  have hBridge6 : (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) = N3.frac (8032421906893620957249) (1414043017567587533901889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P05LogY ^ 2) = (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) := pow_two q11EdgeS002G032082P05LogY
  have hBridge8 : (q11EdgeS002G032082P05LogY ^ 2) = N3.frac (8032421906893620957249) (1414043017567587533901889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P05LogH3 = N3.frac (22092321475970322033478675936553027438510083814071) (153962859475936947360739385013447157608306988160717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P05LogH4 = N3.frac (15626764990405505461536020) (139990258739191165856287011) := rfl
  have hInt19 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139990258739191165856287011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21994694210848135337248483573349593944043855451531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8032421906893620957249 : Int) * (15626764990405505461536020 : Int) * (21994694210848135337248483573349593944043855451531 : Int) = (13946752160312385175741766171919070638032623220 : Int) * 1414043017567587533901889 * 139990258739191165856287011 := rfl
  have hBridge23 : ((q11EdgeS002G032082P05LogY ^ 2) * q11EdgeS002G032082P05LogH4) = N3.frac (13946752160312385175741766171919070638032623220) (21994694210848135337248483573349593944043855451531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21994694210848135337248483573349593944043855451531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (153962859475936947360739385013447157608306988160717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21994694210848135337248483573349593944043855451531 + (13946752160312385175741766171919070638032623220 : Int) * 7) * (153962859475936947360739385013447157608306988160717 : Int) = (22092321475970322033478675936553027438510083814071 : Int) * 7 * 21994694210848135337248483573349593944043855451531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082P05LogY ^ 2) * q11EdgeS002G032082P05LogH4)) = N3.frac (22092321475970322033478675936553027438510083814071) (153962859475936947360739385013447157608306988160717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (153962859475936947360739385013447157608306988160717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153962859475936947360739385013447157608306988160717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22092321475970322033478675936553027438510083814071 : Int) * 153962859475936947360739385013447157608306988160717 = (22092321475970322033478675936553027438510083814071 : Int) * 153962859475936947360739385013447157608306988160717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082P05LogY ^ 2) * q11EdgeS002G032082P05LogH4)) = q11EdgeS002G032082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P05LogY ^ 2) 3 2 q11EdgeS002G032082P05LogH4 q11EdgeS002G032082P05LogH3 q11EdgeS002G032082P05LogH4_exact hBridge32
theorem q11EdgeS002G032082P05LogH2_exact : hsum (q11EdgeS002G032082P05LogY ^ 2) 2 4 = q11EdgeS002G032082P05LogH2 := by
  have hBridge1 : q11EdgeS002G032082P05LogY = N3.frac (89623779807) (1189135407583) := rfl
  have hInt2 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89623779807 : Int) * (89623779807 : Int) * (1414043017567587533901889 : Int) = (8032421906893620957249 : Int) * 1189135407583 * 1189135407583 := rfl
  have hBridge6 : (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) = N3.frac (8032421906893620957249) (1414043017567587533901889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P05LogY ^ 2) = (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) := pow_two q11EdgeS002G032082P05LogY
  have hBridge8 : (q11EdgeS002G032082P05LogY ^ 2) = N3.frac (8032421906893620957249) (1414043017567587533901889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P05LogH2 = N3.frac (218597380641676921814044230629582208500192240240112986183306927526220147808) (1088550532033441598350901207605328152142372225120587674040944753932209472065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P05LogH3 = N3.frac (22092321475970322033478675936553027438510083814071) (153962859475936947360739385013447157608306988160717) := rfl
  have hInt19 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (153962859475936947360739385013447157608306988160717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (217710106406688319670180241521065630428474445024117534808188950786441894413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8032421906893620957249 : Int) * (22092321475970322033478675936553027438510083814071 : Int) * (217710106406688319670180241521065630428474445024117534808188950786441894413 : Int) = (177454846997720428772797821703315614343559043199090275023595347955650679 : Int) * 1414043017567587533901889 * 153962859475936947360739385013447157608306988160717 := rfl
  have hBridge23 : ((q11EdgeS002G032082P05LogY ^ 2) * q11EdgeS002G032082P05LogH3) = N3.frac (177454846997720428772797821703315614343559043199090275023595347955650679) (217710106406688319670180241521065630428474445024117534808188950786441894413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (217710106406688319670180241521065630428474445024117534808188950786441894413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1088550532033441598350901207605328152142372225120587674040944753932209472065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 217710106406688319670180241521065630428474445024117534808188950786441894413 + (177454846997720428772797821703315614343559043199090275023595347955650679 : Int) * 5) * (1088550532033441598350901207605328152142372225120587674040944753932209472065 : Int) = (218597380641676921814044230629582208500192240240112986183306927526220147808 : Int) * 5 * 217710106406688319670180241521065630428474445024117534808188950786441894413 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082P05LogY ^ 2) * q11EdgeS002G032082P05LogH3)) = N3.frac (218597380641676921814044230629582208500192240240112986183306927526220147808) (1088550532033441598350901207605328152142372225120587674040944753932209472065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1088550532033441598350901207605328152142372225120587674040944753932209472065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1088550532033441598350901207605328152142372225120587674040944753932209472065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (218597380641676921814044230629582208500192240240112986183306927526220147808 : Int) * 1088550532033441598350901207605328152142372225120587674040944753932209472065 = (218597380641676921814044230629582208500192240240112986183306927526220147808 : Int) * 1088550532033441598350901207605328152142372225120587674040944753932209472065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082P05LogY ^ 2) * q11EdgeS002G032082P05LogH3)) = q11EdgeS002G032082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P05LogY ^ 2) 2 3 q11EdgeS002G032082P05LogH3 q11EdgeS002G032082P05LogH2 q11EdgeS002G032082P05LogH3_exact hBridge32
theorem q11EdgeS002G032082P05LogH1_exact : hsum (q11EdgeS002G032082P05LogY ^ 2) 1 5 = q11EdgeS002G032082P05LogH1 := by
  have hBridge1 : q11EdgeS002G032082P05LogY = N3.frac (89623779807) (1189135407583) := rfl
  have hInt2 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89623779807 : Int) * (89623779807 : Int) * (1414043017567587533901889 : Int) = (8032421906893620957249 : Int) * 1189135407583 * 1189135407583 := rfl
  have hBridge6 : (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) = N3.frac (8032421906893620957249) (1414043017567587533901889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P05LogY ^ 2) = (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) := pow_two q11EdgeS002G032082P05LogY
  have hBridge8 : (q11EdgeS002G032082P05LogY ^ 2) = N3.frac (8032421906893620957249) (1414043017567587533901889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P05LogH1 = N3.frac (1544524878258537922361545661831749150691356127106856839878690314863026389238133939767008919883411361) (4617771837274111843889582728091565179930880052507255503735951091624541297944674800318316702588692355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P05LogH2 = N3.frac (218597380641676921814044230629582208500192240240112986183306927526220147808) (1088550532033441598350901207605328152142372225120587674040944753932209472065) := rfl
  have hInt19 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1088550532033441598350901207605328152142372225120587674040944753932209472065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1539257279091370614629860909363855059976960017502418501245317030541513765981558266772772234196230785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8032421906893620957249 : Int) * (218597380641676921814044230629582208500192240240112986183306927526220147808 : Int) * (1539257279091370614629860909363855059976960017502418501245317030541513765981558266772772234196230785 : Int) = (1755866389055769243894917489298030238132036534812779544457761440504207752191890998078895229060192 : Int) * 1414043017567587533901889 * 1088550532033441598350901207605328152142372225120587674040944753932209472065 := rfl
  have hBridge23 : ((q11EdgeS002G032082P05LogY ^ 2) * q11EdgeS002G032082P05LogH2) = N3.frac (1755866389055769243894917489298030238132036534812779544457761440504207752191890998078895229060192) (1539257279091370614629860909363855059976960017502418501245317030541513765981558266772772234196230785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1539257279091370614629860909363855059976960017502418501245317030541513765981558266772772234196230785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4617771837274111843889582728091565179930880052507255503735951091624541297944674800318316702588692355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1539257279091370614629860909363855059976960017502418501245317030541513765981558266772772234196230785 + (1755866389055769243894917489298030238132036534812779544457761440504207752191890998078895229060192 : Int) * 3) * (4617771837274111843889582728091565179930880052507255503735951091624541297944674800318316702588692355 : Int) = (1544524878258537922361545661831749150691356127106856839878690314863026389238133939767008919883411361 : Int) * 3 * 1539257279091370614629860909363855059976960017502418501245317030541513765981558266772772234196230785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082P05LogY ^ 2) * q11EdgeS002G032082P05LogH2)) = N3.frac (1544524878258537922361545661831749150691356127106856839878690314863026389238133939767008919883411361) (4617771837274111843889582728091565179930880052507255503735951091624541297944674800318316702588692355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4617771837274111843889582728091565179930880052507255503735951091624541297944674800318316702588692355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4617771837274111843889582728091565179930880052507255503735951091624541297944674800318316702588692355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1544524878258537922361545661831749150691356127106856839878690314863026389238133939767008919883411361 : Int) * 4617771837274111843889582728091565179930880052507255503735951091624541297944674800318316702588692355 = (1544524878258537922361545661831749150691356127106856839878690314863026389238133939767008919883411361 : Int) * 4617771837274111843889582728091565179930880052507255503735951091624541297944674800318316702588692355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082P05LogY ^ 2) * q11EdgeS002G032082P05LogH2)) = q11EdgeS002G032082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P05LogY ^ 2) 1 4 q11EdgeS002G032082P05LogH2 q11EdgeS002G032082P05LogH1 q11EdgeS002G032082P05LogH2_exact hBridge32
theorem q11EdgeS002G032082P05LogH0_exact : hsum (q11EdgeS002G032082P05LogY ^ 2) 0 6 = q11EdgeS002G032082P05LogH0 := by
  have hBridge1 : q11EdgeS002G032082P05LogY = N3.frac (89623779807) (1189135407583) := rfl
  have hInt2 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89623779807 : Int) * (89623779807 : Int) * (1414043017567587533901889 : Int) = (8032421906893620957249 : Int) * 1189135407583 * 1189135407583 := rfl
  have hBridge6 : (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) = N3.frac (8032421906893620957249) (1414043017567587533901889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P05LogY ^ 2) = (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) := pow_two q11EdgeS002G032082P05LogY
  have hBridge8 : (q11EdgeS002G032082P05LogY ^ 2) = N3.frac (8032421906893620957249) (1414043017567587533901889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P05LogH0 = N3.frac (2180711432895191326636126560986924274377848697157654074890908955266982179871368065973267237953070011089817794909105278754828) (2176576007739235965656355595496122773697414212184640311658941382869028910233175801785728992517324016889443991683807791452865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P05LogH1 = N3.frac (1544524878258537922361545661831749150691356127106856839878690314863026389238133939767008919883411361) (4617771837274111843889582728091565179930880052507255503735951091624541297944674800318316702588692355) := rfl
  have hInt19 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4617771837274111843889582728091565179930880052507255503735951091624541297944674800318316702588692355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2176576007739235965656355595496122773697414212184640311658941382869028910233175801785728992517324016889443991683807791452865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8032421906893620957249 : Int) * (1544524878258537922361545661831749150691356127106856839878690314863026389238133939767008919883411361 : Int) * (2176576007739235965656355595496122773697414212184640311658941382869028910233175801785728992517324016889443991683807791452865 : Int) = (4135425155955360979770965490801500680434484973013763231967572397953269638192264187538245435745994200373803225297487301963 : Int) * 1414043017567587533901889 * 4617771837274111843889582728091565179930880052507255503735951091624541297944674800318316702588692355 := rfl
  have hBridge23 : ((q11EdgeS002G032082P05LogY ^ 2) * q11EdgeS002G032082P05LogH1) = N3.frac (4135425155955360979770965490801500680434484973013763231967572397953269638192264187538245435745994200373803225297487301963) (2176576007739235965656355595496122773697414212184640311658941382869028910233175801785728992517324016889443991683807791452865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2176576007739235965656355595496122773697414212184640311658941382869028910233175801785728992517324016889443991683807791452865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2176576007739235965656355595496122773697414212184640311658941382869028910233175801785728992517324016889443991683807791452865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2176576007739235965656355595496122773697414212184640311658941382869028910233175801785728992517324016889443991683807791452865 + (4135425155955360979770965490801500680434484973013763231967572397953269638192264187538245435745994200373803225297487301963 : Int) * 1) * (2176576007739235965656355595496122773697414212184640311658941382869028910233175801785728992517324016889443991683807791452865 : Int) = (2180711432895191326636126560986924274377848697157654074890908955266982179871368065973267237953070011089817794909105278754828 : Int) * 1 * 2176576007739235965656355595496122773697414212184640311658941382869028910233175801785728992517324016889443991683807791452865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082P05LogY ^ 2) * q11EdgeS002G032082P05LogH1)) = N3.frac (2180711432895191326636126560986924274377848697157654074890908955266982179871368065973267237953070011089817794909105278754828) (2176576007739235965656355595496122773697414212184640311658941382869028910233175801785728992517324016889443991683807791452865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2176576007739235965656355595496122773697414212184640311658941382869028910233175801785728992517324016889443991683807791452865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2176576007739235965656355595496122773697414212184640311658941382869028910233175801785728992517324016889443991683807791452865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2180711432895191326636126560986924274377848697157654074890908955266982179871368065973267237953070011089817794909105278754828 : Int) * 2176576007739235965656355595496122773697414212184640311658941382869028910233175801785728992517324016889443991683807791452865 = (2180711432895191326636126560986924274377848697157654074890908955266982179871368065973267237953070011089817794909105278754828 : Int) * 2176576007739235965656355595496122773697414212184640311658941382869028910233175801785728992517324016889443991683807791452865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082P05LogY ^ 2) * q11EdgeS002G032082P05LogH1)) = q11EdgeS002G032082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P05LogY ^ 2) 0 5 q11EdgeS002G032082P05LogH1 q11EdgeS002G032082P05LogH0 q11EdgeS002G032082P05LogH1_exact hBridge32
theorem q11EdgeS002G032082P05LogP0_exact : (q11EdgeS002G032082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G032082P05LogP0 := by
  have hBridge1 : q11EdgeS002G032082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G032082P05LogP1_exact : (q11EdgeS002G032082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G032082P05LogP1 := by
  have hBridge1 : q11EdgeS002G032082P05LogP1 = N3.frac (8032421906893620957249) (1414043017567587533901889) := rfl
  have hBridge2 : q11EdgeS002G032082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082P05LogY = N3.frac (89623779807) (1189135407583) := rfl
  have hInt4 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89623779807 : Int) * (89623779807 : Int) * (1414043017567587533901889 : Int) = (8032421906893620957249 : Int) * 1189135407583 * 1189135407583 := rfl
  have hBridge8 : (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) = N3.frac (8032421906893620957249) (1414043017567587533901889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P05LogY ^ 2) = (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) := pow_two q11EdgeS002G032082P05LogY
  have hBridge10 : (q11EdgeS002G032082P05LogY ^ 2) = N3.frac (8032421906893620957249) (1414043017567587533901889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8032421906893620957249 : Int) * (1414043017567587533901889 : Int) = (8032421906893620957249 : Int) * 1 * 1414043017567587533901889 := rfl
  have hBridge15 : (q11EdgeS002G032082P05LogP0 * (q11EdgeS002G032082P05LogY ^ 2)) = N3.frac (8032421906893620957249) (1414043017567587533901889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8032421906893620957249 : Int) * 1414043017567587533901889 = (8032421906893620957249 : Int) * 1414043017567587533901889 := rfl
  have hBridge19 : (q11EdgeS002G032082P05LogP0 * (q11EdgeS002G032082P05LogY ^ 2)) = q11EdgeS002G032082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P05LogY ^ 2) 0 q11EdgeS002G032082P05LogP0 q11EdgeS002G032082P05LogP1 q11EdgeS002G032082P05LogP0_exact hBridge19
theorem q11EdgeS002G032082P05LogP2_exact : (q11EdgeS002G032082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G032082P05LogP2 := by
  have hBridge1 : q11EdgeS002G032082P05LogP2 = N3.frac (64519801690344553942133672608422619085648001) (1999517655531648667022589415759053994913077768321) := rfl
  have hBridge2 : q11EdgeS002G032082P05LogP1 = N3.frac (8032421906893620957249) (1414043017567587533901889) := rfl
  have hBridge3 : q11EdgeS002G032082P05LogY = N3.frac (89623779807) (1189135407583) := rfl
  have hInt4 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89623779807 : Int) * (89623779807 : Int) * (1414043017567587533901889 : Int) = (8032421906893620957249 : Int) * 1189135407583 * 1189135407583 := rfl
  have hBridge8 : (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) = N3.frac (8032421906893620957249) (1414043017567587533901889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P05LogY ^ 2) = (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) := pow_two q11EdgeS002G032082P05LogY
  have hBridge10 : (q11EdgeS002G032082P05LogY ^ 2) = N3.frac (8032421906893620957249) (1414043017567587533901889) := hBridge9.trans hBridge8
  have hInt11 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1999517655531648667022589415759053994913077768321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8032421906893620957249 : Int) * (8032421906893620957249 : Int) * (1999517655531648667022589415759053994913077768321 : Int) = (64519801690344553942133672608422619085648001 : Int) * 1414043017567587533901889 * 1414043017567587533901889 := rfl
  have hBridge15 : (q11EdgeS002G032082P05LogP1 * (q11EdgeS002G032082P05LogY ^ 2)) = N3.frac (64519801690344553942133672608422619085648001) (1999517655531648667022589415759053994913077768321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1999517655531648667022589415759053994913077768321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1999517655531648667022589415759053994913077768321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64519801690344553942133672608422619085648001 : Int) * 1999517655531648667022589415759053994913077768321 = (64519801690344553942133672608422619085648001 : Int) * 1999517655531648667022589415759053994913077768321 := rfl
  have hBridge19 : (q11EdgeS002G032082P05LogP1 * (q11EdgeS002G032082P05LogY ^ 2)) = q11EdgeS002G032082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P05LogY ^ 2) 1 q11EdgeS002G032082P05LogP1 q11EdgeS002G032082P05LogP2 q11EdgeS002G032082P05LogP1_exact hBridge19
theorem q11EdgeS002G032082P05LogP3_exact : (q11EdgeS002G032082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G032082P05LogP3 := by
  have hBridge1 : q11EdgeS002G032082P05LogP3 = N3.frac (518250268525955670720634516814529414719307285044770369771083309249) (2827403979307640515197145993780073122447720065248279672833622737486258369) := rfl
  have hBridge2 : q11EdgeS002G032082P05LogP2 = N3.frac (64519801690344553942133672608422619085648001) (1999517655531648667022589415759053994913077768321) := rfl
  have hBridge3 : q11EdgeS002G032082P05LogY = N3.frac (89623779807) (1189135407583) := rfl
  have hInt4 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89623779807 : Int) * (89623779807 : Int) * (1414043017567587533901889 : Int) = (8032421906893620957249 : Int) * 1189135407583 * 1189135407583 := rfl
  have hBridge8 : (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) = N3.frac (8032421906893620957249) (1414043017567587533901889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P05LogY ^ 2) = (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) := pow_two q11EdgeS002G032082P05LogY
  have hBridge10 : (q11EdgeS002G032082P05LogY ^ 2) = N3.frac (8032421906893620957249) (1414043017567587533901889) := hBridge9.trans hBridge8
  have hInt11 : (1999517655531648667022589415759053994913077768321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2827403979307640515197145993780073122447720065248279672833622737486258369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64519801690344553942133672608422619085648001 : Int) * (8032421906893620957249 : Int) * (2827403979307640515197145993780073122447720065248279672833622737486258369 : Int) = (518250268525955670720634516814529414719307285044770369771083309249 : Int) * 1999517655531648667022589415759053994913077768321 * 1414043017567587533901889 := rfl
  have hBridge15 : (q11EdgeS002G032082P05LogP2 * (q11EdgeS002G032082P05LogY ^ 2)) = N3.frac (518250268525955670720634516814529414719307285044770369771083309249) (2827403979307640515197145993780073122447720065248279672833622737486258369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2827403979307640515197145993780073122447720065248279672833622737486258369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2827403979307640515197145993780073122447720065248279672833622737486258369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (518250268525955670720634516814529414719307285044770369771083309249 : Int) * 2827403979307640515197145993780073122447720065248279672833622737486258369 = (518250268525955670720634516814529414719307285044770369771083309249 : Int) * 2827403979307640515197145993780073122447720065248279672833622737486258369 := rfl
  have hBridge19 : (q11EdgeS002G032082P05LogP2 * (q11EdgeS002G032082P05LogY ^ 2)) = q11EdgeS002G032082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P05LogY ^ 2) 2 q11EdgeS002G032082P05LogP2 q11EdgeS002G032082P05LogP3 q11EdgeS002G032082P05LogP2_exact hBridge19
theorem q11EdgeS002G032082P05LogP4_exact : (q11EdgeS002G032082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G032082P05LogP4 := by
  have hBridge1 : q11EdgeS002G032082P05LogP4 = N3.frac (4162804810161387960136063301752664668445193039311934795592856778218867168404818075296001) (3998070854782780817220417946399623532407688357149138964273550728679256535017034459150057751159041) := rfl
  have hBridge2 : q11EdgeS002G032082P05LogP3 = N3.frac (518250268525955670720634516814529414719307285044770369771083309249) (2827403979307640515197145993780073122447720065248279672833622737486258369) := rfl
  have hBridge3 : q11EdgeS002G032082P05LogY = N3.frac (89623779807) (1189135407583) := rfl
  have hInt4 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89623779807 : Int) * (89623779807 : Int) * (1414043017567587533901889 : Int) = (8032421906893620957249 : Int) * 1189135407583 * 1189135407583 := rfl
  have hBridge8 : (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) = N3.frac (8032421906893620957249) (1414043017567587533901889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P05LogY ^ 2) = (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) := pow_two q11EdgeS002G032082P05LogY
  have hBridge10 : (q11EdgeS002G032082P05LogY ^ 2) = N3.frac (8032421906893620957249) (1414043017567587533901889) := hBridge9.trans hBridge8
  have hInt11 : (2827403979307640515197145993780073122447720065248279672833622737486258369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3998070854782780817220417946399623532407688357149138964273550728679256535017034459150057751159041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (518250268525955670720634516814529414719307285044770369771083309249 : Int) * (8032421906893620957249 : Int) * (3998070854782780817220417946399623532407688357149138964273550728679256535017034459150057751159041 : Int) = (4162804810161387960136063301752664668445193039311934795592856778218867168404818075296001 : Int) * 2827403979307640515197145993780073122447720065248279672833622737486258369 * 1414043017567587533901889 := rfl
  have hBridge15 : (q11EdgeS002G032082P05LogP3 * (q11EdgeS002G032082P05LogY ^ 2)) = N3.frac (4162804810161387960136063301752664668445193039311934795592856778218867168404818075296001) (3998070854782780817220417946399623532407688357149138964273550728679256535017034459150057751159041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3998070854782780817220417946399623532407688357149138964273550728679256535017034459150057751159041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3998070854782780817220417946399623532407688357149138964273550728679256535017034459150057751159041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4162804810161387960136063301752664668445193039311934795592856778218867168404818075296001 : Int) * 3998070854782780817220417946399623532407688357149138964273550728679256535017034459150057751159041 = (4162804810161387960136063301752664668445193039311934795592856778218867168404818075296001 : Int) * 3998070854782780817220417946399623532407688357149138964273550728679256535017034459150057751159041 := rfl
  have hBridge19 : (q11EdgeS002G032082P05LogP3 * (q11EdgeS002G032082P05LogY ^ 2)) = q11EdgeS002G032082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P05LogY ^ 2) 3 q11EdgeS002G032082P05LogP3 q11EdgeS002G032082P05LogP4 q11EdgeS002G032082P05LogP3_exact hBridge19
theorem q11EdgeS002G032082P05LogP5_exact : (q11EdgeS002G032082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G032082P05LogP5 := by
  have hBridge1 : q11EdgeS002G032082P05LogP5 = N3.frac (33437404551262473665658730836716044216690071269820398827646217902833772126617553956214647483387616172641661249) (5653444175946067443263261287002916295317958992687377432880367228231243922683573511131763616928114329582971406970929328449) := rfl
  have hBridge2 : q11EdgeS002G032082P05LogP4 = N3.frac (4162804810161387960136063301752664668445193039311934795592856778218867168404818075296001) (3998070854782780817220417946399623532407688357149138964273550728679256535017034459150057751159041) := rfl
  have hBridge3 : q11EdgeS002G032082P05LogY = N3.frac (89623779807) (1189135407583) := rfl
  have hInt4 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89623779807 : Int) * (89623779807 : Int) * (1414043017567587533901889 : Int) = (8032421906893620957249 : Int) * 1189135407583 * 1189135407583 := rfl
  have hBridge8 : (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) = N3.frac (8032421906893620957249) (1414043017567587533901889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P05LogY ^ 2) = (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) := pow_two q11EdgeS002G032082P05LogY
  have hBridge10 : (q11EdgeS002G032082P05LogY ^ 2) = N3.frac (8032421906893620957249) (1414043017567587533901889) := hBridge9.trans hBridge8
  have hInt11 : (3998070854782780817220417946399623532407688357149138964273550728679256535017034459150057751159041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5653444175946067443263261287002916295317958992687377432880367228231243922683573511131763616928114329582971406970929328449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4162804810161387960136063301752664668445193039311934795592856778218867168404818075296001 : Int) * (8032421906893620957249 : Int) * (5653444175946067443263261287002916295317958992687377432880367228231243922683573511131763616928114329582971406970929328449 : Int) = (33437404551262473665658730836716044216690071269820398827646217902833772126617553956214647483387616172641661249 : Int) * 3998070854782780817220417946399623532407688357149138964273550728679256535017034459150057751159041 * 1414043017567587533901889 := rfl
  have hBridge15 : (q11EdgeS002G032082P05LogP4 * (q11EdgeS002G032082P05LogY ^ 2)) = N3.frac (33437404551262473665658730836716044216690071269820398827646217902833772126617553956214647483387616172641661249) (5653444175946067443263261287002916295317958992687377432880367228231243922683573511131763616928114329582971406970929328449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5653444175946067443263261287002916295317958992687377432880367228231243922683573511131763616928114329582971406970929328449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5653444175946067443263261287002916295317958992687377432880367228231243922683573511131763616928114329582971406970929328449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33437404551262473665658730836716044216690071269820398827646217902833772126617553956214647483387616172641661249 : Int) * 5653444175946067443263261287002916295317958992687377432880367228231243922683573511131763616928114329582971406970929328449 = (33437404551262473665658730836716044216690071269820398827646217902833772126617553956214647483387616172641661249 : Int) * 5653444175946067443263261287002916295317958992687377432880367228231243922683573511131763616928114329582971406970929328449 := rfl
  have hBridge19 : (q11EdgeS002G032082P05LogP4 * (q11EdgeS002G032082P05LogY ^ 2)) = q11EdgeS002G032082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P05LogY ^ 2) 4 q11EdgeS002G032082P05LogP4 q11EdgeS002G032082P05LogP5 q11EdgeS002G032082P05LogP4_exact hBridge19
theorem q11EdgeS002G032082P05LogP6_exact : (q11EdgeS002G032082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G032082P05LogP6 := by
  have hBridge1 : q11EdgeS002G032082P05LogP6 = N3.frac (268583340827225158890806550501553271696266565428921800099333136865439541314299802799549012282509899550866688094207155564388968944001) (7994213262204680474634683791106141409791519391040733092930481790800302594863256234721502688404454238376937847515535503179233170146319107422540161) := rfl
  have hBridge2 : q11EdgeS002G032082P05LogP5 = N3.frac (33437404551262473665658730836716044216690071269820398827646217902833772126617553956214647483387616172641661249) (5653444175946067443263261287002916295317958992687377432880367228231243922683573511131763616928114329582971406970929328449) := rfl
  have hBridge3 : q11EdgeS002G032082P05LogY = N3.frac (89623779807) (1189135407583) := rfl
  have hInt4 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89623779807 : Int) * (89623779807 : Int) * (1414043017567587533901889 : Int) = (8032421906893620957249 : Int) * 1189135407583 * 1189135407583 := rfl
  have hBridge8 : (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) = N3.frac (8032421906893620957249) (1414043017567587533901889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P05LogY ^ 2) = (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) := pow_two q11EdgeS002G032082P05LogY
  have hBridge10 : (q11EdgeS002G032082P05LogY ^ 2) = N3.frac (8032421906893620957249) (1414043017567587533901889) := hBridge9.trans hBridge8
  have hInt11 : (5653444175946067443263261287002916295317958992687377432880367228231243922683573511131763616928114329582971406970929328449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7994213262204680474634683791106141409791519391040733092930481790800302594863256234721502688404454238376937847515535503179233170146319107422540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33437404551262473665658730836716044216690071269820398827646217902833772126617553956214647483387616172641661249 : Int) * (8032421906893620957249 : Int) * (7994213262204680474634683791106141409791519391040733092930481790800302594863256234721502688404454238376937847515535503179233170146319107422540161 : Int) = (268583340827225158890806550501553271696266565428921800099333136865439541314299802799549012282509899550866688094207155564388968944001 : Int) * 5653444175946067443263261287002916295317958992687377432880367228231243922683573511131763616928114329582971406970929328449 * 1414043017567587533901889 := rfl
  have hBridge15 : (q11EdgeS002G032082P05LogP5 * (q11EdgeS002G032082P05LogY ^ 2)) = N3.frac (268583340827225158890806550501553271696266565428921800099333136865439541314299802799549012282509899550866688094207155564388968944001) (7994213262204680474634683791106141409791519391040733092930481790800302594863256234721502688404454238376937847515535503179233170146319107422540161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7994213262204680474634683791106141409791519391040733092930481790800302594863256234721502688404454238376937847515535503179233170146319107422540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7994213262204680474634683791106141409791519391040733092930481790800302594863256234721502688404454238376937847515535503179233170146319107422540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (268583340827225158890806550501553271696266565428921800099333136865439541314299802799549012282509899550866688094207155564388968944001 : Int) * 7994213262204680474634683791106141409791519391040733092930481790800302594863256234721502688404454238376937847515535503179233170146319107422540161 = (268583340827225158890806550501553271696266565428921800099333136865439541314299802799549012282509899550866688094207155564388968944001 : Int) * 7994213262204680474634683791106141409791519391040733092930481790800302594863256234721502688404454238376937847515535503179233170146319107422540161 := rfl
  have hBridge19 : (q11EdgeS002G032082P05LogP5 * (q11EdgeS002G032082P05LogY ^ 2)) = q11EdgeS002G032082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P05LogY ^ 2) 5 q11EdgeS002G032082P05LogP5 q11EdgeS002G032082P05LogP6 q11EdgeS002G032082P05LogP5_exact hBridge19
def q11EdgeS002G032082P05LogPositive : QI := ⟨((232044039225 : Rat) / 274877906944), ((464088078451 : Rat) / 549755813888)⟩
theorem q11EdgeS002G032082P05LogPositive_exact : logPos q11EdgeS002G032082P05LogArgument q11EdgeS002G032082P05LogK = q11EdgeS002G032082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G032082P05LogArgument q11EdgeS002G032082P05LogK q11EdgeS002G032082P05LogDown q11EdgeS002G032082P05LogUp q11EdgeS002G032082P05LogY q11EdgeS002G032082P05LogH0 q11EdgeS002G032082P05LogP6 q11EdgeS002G032082P05LogPositive
    q11EdgeS002G032082P05LogDown_exact q11EdgeS002G032082P05LogUp_exact q11EdgeS002G032082P05LogY_exact q11EdgeS002G032082P05LogH0_exact q11EdgeS002G032082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P05LogDown = N3.frac (639379593695) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G032082P05LogUp = N3.frac (1278759187391) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G032082P05LogY = N3.frac (89623779807) (1189135407583) := rfl
  have hBridge7 : q11EdgeS002G032082P05LogH0 = N3.frac (2180711432895191326636126560986924274377848697157654074890908955266982179871368065973267237953070011089817794909105278754828) (2176576007739235965656355595496122773697414212184640311658941382869028910233175801785728992517324016889443991683807791452865) := rfl
  have hBridge8 : q11EdgeS002G032082P05LogP6 = N3.frac (268583340827225158890806550501553271696266565428921800099333136865439541314299802799549012282509899550866688094207155564388968944001) (7994213262204680474634683791106141409791519391040733092930481790800302594863256234721502688404454238376937847515535503179233170146319107422540161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (639379593695 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 639379593694 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G032082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1189135407583 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1189135407582 rfl
  have hInt15 : (0 : Int) * 1189135407583 ≤ (89623779807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89623779807 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G032082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2176576007739235965656355595496122773697414212184640311658941382869028910233175801785728992517324016889443991683807791452865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2588243598098375322401783001164664633596883121119359101856807408204268347077537826624965664749868052012303756901175240550733685508075295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89623779807 : Int) * (2180711432895191326636126560986924274377848697157654074890908955266982179871368065973267237953070011089817794909105278754828 : Int) * (2588243598098375322401783001164664633596883121119359101856807408204268347077537826624965664749868052012303756901175240550733685508075295 : Int) = (195443601284406083967572420913276257773023563552419415572699111752932423786184359128639552082673020073568878150683937082504059810158196 : Int) * 1189135407583 * 2176576007739235965656355595496122773697414212184640311658941382869028910233175801785728992517324016889443991683807791452865 := rfl
  have hBridge21 : (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogH0) = N3.frac (195443601284406083967572420913276257773023563552419415572699111752932423786184359128639552082673020073568878150683937082504059810158196) (2588243598098375322401783001164664633596883121119359101856807408204268347077537826624965664749868052012303756901175240550733685508075295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2588243598098375322401783001164664633596883121119359101856807408204268347077537826624965664749868052012303756901175240550733685508075295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2588243598098375322401783001164664633596883121119359101856807408204268347077537826624965664749868052012303756901175240550733685508075295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (195443601284406083967572420913276257773023563552419415572699111752932423786184359128639552082673020073568878150683937082504059810158196 : Int) * (2588243598098375322401783001164664633596883121119359101856807408204268347077537826624965664749868052012303756901175240550733685508075295 : Int) = (390887202568812167935144841826552515546047127104838831145398223505864847572368718257279104165346040147137756301367874165008119620316392 : Int) * 1 * 2588243598098375322401783001164664633596883121119359101856807408204268347077537826624965664749868052012303756901175240550733685508075295 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogH0)) = N3.frac (390887202568812167935144841826552515546047127104838831145398223505864847572368718257279104165346040147137756301367874165008119620316392) (2588243598098375322401783001164664633596883121119359101856807408204268347077537826624965664749868052012303756901175240550733685508075295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7994213262204680474634683791106141409791519391040733092930481790800302594863256234721502688404454238376937847515535503179233170146319107422540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9506202045857186765374996602965325095746872638122070105017004680187877565902450724826120015870060938705031827692845014497544428083336359552083054951921440863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89623779807 : Int) * (268583340827225158890806550501553271696266565428921800099333136865439541314299802799549012282509899550866688094207155564388968944001 : Int) * (9506202045857186765374996602965325095746872638122070105017004680187877565902450724826120015870060938705031827692845014497544428083336359552083054951921440863 : Int) = (24071454198127660871240234638784435833986640043977845921524703785966747639023884906490302835712005714644564249766570582546591763136906937587807 : Int) * 1189135407583 * 7994213262204680474634683791106141409791519391040733092930481790800302594863256234721502688404454238376937847515535503179233170146319107422540161 := rfl
  have hBridge31 : (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogP6) = N3.frac (24071454198127660871240234638784435833986640043977845921524703785966747639023884906490302835712005714644564249766570582546591763136906937587807) (9506202045857186765374996602965325095746872638122070105017004680187877565902450724826120015870060938705031827692845014497544428083336359552083054951921440863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1189135407583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (89623779807 : Int) * (89623779807 : Int) * (1414043017567587533901889 : Int) = (8032421906893620957249 : Int) * 1189135407583 * 1189135407583 := rfl
  have hBridge36 : (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) = N3.frac (8032421906893620957249) (1414043017567587533901889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G032082P05LogY ^ 2) = (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogY) := pow_two q11EdgeS002G032082P05LogY
  have hBridge38 : (q11EdgeS002G032082P05LogY ^ 2) = N3.frac (8032421906893620957249) (1414043017567587533901889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1414043017567587533901889 - (8032421906893620957249 : Int) * 1) * (1414043017567587533901889 : Int) = (1406010595660693912944640 : Int) * 1 * 1414043017567587533901889 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G032082P05LogY ^ 2)) = N3.frac (1406010595660693912944640) (1414043017567587533901889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9506202045857186765374996602965325095746872638122070105017004680187877565902450724826120015870060938705031827692845014497544428083336359552083054951921440863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1414043017567587533901889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9452202397603309989779162419838857989161594167350252718442686348785618578049945377045421042944634182944385825658442997657772168425670844701567708889486458880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1406010595660693912944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (24071454198127660871240234638784435833986640043977845921524703785966747639023884906490302835712005714644564249766570582546591763136906937587807 : Int) * 1414043017567587533901889 * (9452202397603309989779162419838857989161594167350252718442686348785618578049945377045421042944634182944385825658442997657772168425670844701567708889486458880 : Int) = (24071454198127660871240234638784435833986640043977845921524703785966747639023884906490302835712005714644564249766570582546591763136906937587807 : Int) * 9506202045857186765374996602965325095746872638122070105017004680187877565902450724826120015870060938705031827692845014497544428083336359552083054951921440863 * (1406010595660693912944640 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogP6) / ((1 : Rat) - (q11EdgeS002G032082P05LogY ^ 2))) = N3.frac (24071454198127660871240234638784435833986640043977845921524703785966747639023884906490302835712005714644564249766570582546591763136906937587807) (9452202397603309989779162419838857989161594167350252718442686348785618578049945377045421042944634182944385825658442997657772168425670844701567708889486458880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9452202397603309989779162419838857989161594167350252718442686348785618578049945377045421042944634182944385825658442997657772168425670844701567708889486458880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4726101198801654994889581209919428994580797083675126359221343174392809289024972688522710521472317091472192912829221498828886084212835422350783854444743229440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (24071454198127660871240234638784435833986640043977845921524703785966747639023884906490302835712005714644564249766570582546591763136906937587807 : Int) * (4726101198801654994889581209919428994580797083675126359221343174392809289024972688522710521472317091472192912829221498828886084212835422350783854444743229440 : Int) = (24071454198127660871240234638784435833986640043977845921524703785966747639023884906490302835712005714644564249766570582546591763136906937587807 : Int) * 1 * 9452202397603309989779162419838857989161594167350252718442686348785618578049945377045421042944634182944385825658442997657772168425670844701567708889486458880 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogP6) / ((1 : Rat) - (q11EdgeS002G032082P05LogY ^ 2)))) = N3.frac (24071454198127660871240234638784435833986640043977845921524703785966747639023884906490302835712005714644564249766570582546591763136906937587807) (4726101198801654994889581209919428994580797083675126359221343174392809289024972688522710521472317091472192912829221498828886084212835422350783854444743229440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G032082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G032082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G032082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G032082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1278759187391 : Int) * 549755813888 - (639379593695 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G032082P05LogUp - q11EdgeS002G032082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1278759187390 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (639379593695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1278759187390 : Int) = (1 : Int) * 1099511627776 * (639379593695 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G032082P05LogUp - q11EdgeS002G032082P05LogDown) / q11EdgeS002G032082P05LogDown) = N3.frac (1) (1278759187390) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2588243598098375322401783001164664633596883121119359101856807408204268347077537826624965664749868052012303756901175240550733685508075295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4726101198801654994889581209919428994580797083675126359221343174392809289024972688522710521472317091472192912829221498828886084212835422350783854444743229440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (363909792307727434606497753163796032582721375442984729660043424428246315254922897016248710153368416043358854287850055409824228484388327521010356792245228666880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((390887202568812167935144841826552515546047127104838831145398223505864847572368718257279104165346040147137756301367874165008119620316392 : Int) * 4726101198801654994889581209919428994580797083675126359221343174392809289024972688522710521472317091472192912829221498828886084212835422350783854444743229440 - (24071454198127660871240234638784435833986640043977845921524703785966747639023884906490302835712005714644564249766570582546591763136906937587807 : Int) * 2588243598098375322401783001164664633596883121119359101856807408204268347077537826624965664749868052012303756901175240550733685508075295) * (363909792307727434606497753163796032582721375442984729660043424428246315254922897016248710153368416043358854287850055409824228484388327521010356792245228666880 : Int) = (54959154851989938504717300962973566835223403741571616347368718442933999284202443165907446911979710657640164909712495093240147603357076024345968640799923792749 : Int) * 2588243598098375322401783001164664633596883121119359101856807408204268347077537826624965664749868052012303756901175240550733685508075295 * 4726101198801654994889581209919428994580797083675126359221343174392809289024972688522710521472317091472192912829221498828886084212835422350783854444743229440 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogP6) / ((1 : Rat) - (q11EdgeS002G032082P05LogY ^ 2))))) = N3.frac (54959154851989938504717300962973566835223403741571616347368718442933999284202443165907446911979710657640164909712495093240147603357076024345968640799923792749) (363909792307727434606497753163796032582721375442984729660043424428246315254922897016248710153368416043358854287850055409824228484388327521010356792245228666880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G032082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (363909792307727434606497753163796032582721375442984729660043424428246315254922897016248710153368416043358854287850055409824228484388327521010356792245228666880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (34705142241261237583780074421290972955963265938089821783069937174629813695423402501702185645424691776595960072312360325796530579031784774876628569817088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((54959154851989938504717300962973566835223403741571616347368718442933999284202443165907446911979710657640164909712495093240147603357076024345968640799923792749 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 363909792307727434606497753163796032582721375442984729660043424428246315254922897016248710153368416043358854287850055409824228484388327521010356792245228666880) * (34705142241261237583780074421290972955963265938089821783069937174629813695423402501702185645424691776595960072312360325796530579031784774876628569817088000000000000000000000 : Int) = (29297084938835762335250117597163189215578260612717310592137535729829326397101771322275026639525013525258649800640147191579854234041322863647920151698477813162551264802745821 : Int) * 363909792307727434606497753163796032582721375442984729660043424428246315254922897016248710153368416043358854287850055409824228484388327521010356792245228666880 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogP6) / ((1 : Rat) - (q11EdgeS002G032082P05LogY ^ 2))))) + ((q11EdgeS002G032082P05LogK : Rat) * L2.lo)) = N3.frac (29297084938835762335250117597163189215578260612717310592137535729829326397101771322275026639525013525258649800640147191579854234041322863647920151698477813162551264802745821) (34705142241261237583780074421290972955963265938089821783069937174629813695423402501702185645424691776595960072312360325796530579031784774876628569817088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2588243598098375322401783001164664633596883121119359101856807408204268347077537826624965664749868052012303756901175240550733685508075295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4726101198801654994889581209919428994580797083675126359221343174392809289024972688522710521472317091472192912829221498828886084212835422350783854444743229440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (363909792307727434606497753163796032582721375442984729660043424428246315254922897016248710153368416043358854287850055409824228484388327521010356792245228666880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((390887202568812167935144841826552515546047127104838831145398223505864847572368718257279104165346040147137756301367874165008119620316392 : Int) * 4726101198801654994889581209919428994580797083675126359221343174392809289024972688522710521472317091472192912829221498828886084212835422350783854444743229440 + (24071454198127660871240234638784435833986640043977845921524703785966747639023884906490302835712005714644564249766570582546591763136906937587807 : Int) * 2588243598098375322401783001164664633596883121119359101856807408204268347077537826624965664749868052012303756901175240550733685508075295) * (363909792307727434606497753163796032582721375442984729660043424428246315254922897016248710153368416043358854287850055409824228484388327521010356792245228666880 : Int) = (54959154851993645508663812622747737831357776544690050289935491031205914088585482045043856590255310164276864558592550356134611655226788199477491724468312315027 : Int) * 2588243598098375322401783001164664633596883121119359101856807408204268347077537826624965664749868052012303756901175240550733685508075295 * 4726101198801654994889581209919428994580797083675126359221343174392809289024972688522710521472317091472192912829221498828886084212835422350783854444743229440 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogP6) / ((1 : Rat) - (q11EdgeS002G032082P05LogY ^ 2))))) = N3.frac (54959154851993645508663812622747737831357776544690050289935491031205914088585482045043856590255310164276864558592550356134611655226788199477491724468312315027) (363909792307727434606497753163796032582721375442984729660043424428246315254922897016248710153368416043358854287850055409824228484388327521010356792245228666880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (363909792307727434606497753163796032582721375442984729660043424428246315254922897016248710153368416043358854287850055409824228484388327521010356792245228666880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1278759187390 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (363909792307727434606497753163796032582721375442984729660043424428246315254922897016248710153368416043358854287850055409824228484388327521010356792245228666880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((54959154851993645508663812622747737831357776544690050289935491031205914088585482045043856590255310164276864558592550356134611655226788199477491724468312315027 : Int) * 1278759187390 + (1 : Int) * 363909792307727434606497753163796032582721375442984729660043424428246315254922897016248710153368416043358854287850055409824228484388327521010356792245228666880) * (363909792307727434606497753163796032582721375442984729660043424428246315254922897016248710153368416043358854287850055409824228484388327521010356792245228666880 : Int) = (54959154852278225901826408201639235153907305236199975047765687620132760058331603123784490245079173091309788291167476989747628793457324755203897677388134454419 : Int) * 363909792307727434606497753163796032582721375442984729660043424428246315254922897016248710153368416043358854287850055409824228484388327521010356792245228666880 * 1278759187390 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogP6) / ((1 : Rat) - (q11EdgeS002G032082P05LogY ^ 2))))) + ((q11EdgeS002G032082P05LogUp - q11EdgeS002G032082P05LogDown) / q11EdgeS002G032082P05LogDown)) = N3.frac (54959154852278225901826408201639235153907305236199975047765687620132760058331603123784490245079173091309788291167476989747628793457324755203897677388134454419) (363909792307727434606497753163796032582721375442984729660043424428246315254922897016248710153368416043358854287850055409824228484388327521010356792245228666880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G032082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (363909792307727434606497753163796032582721375442984729660043424428246315254922897016248710153368416043358854287850055409824228484388327521010356792245228666880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (34705142241261237583780074421290972955963265938089821783069937174629813695423402501702185645424691776595960072312360325796530579031784774876628569817088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((54959154852278225901826408201639235153907305236199975047765687620132760058331603123784490245079173091309788291167476989747628793457324755203897677388134454419 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 363909792307727434606497753163796032582721375442984729660043424428246315254922897016248710153368416043358854287850055409824228484388327521010356792245228666880) * (34705142241261237583780074421290972955963265938089821783069937174629813695423402501702185645424691776595960072312360325796530579031784774876628569817088000000000000000000000 : Int) = (29297084938863255563921479237232520933383207440395242829093148918824854189440066627746951387788790812807274992482069027722474324944423715304619643683093042692028418274906659 : Int) * 363909792307727434606497753163796032582721375442984729660043424428246315254922897016248710153368416043358854287850055409824228484388327521010356792245228666880 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogP6) / ((1 : Rat) - (q11EdgeS002G032082P05LogY ^ 2))))) + ((q11EdgeS002G032082P05LogUp - q11EdgeS002G032082P05LogDown) / q11EdgeS002G032082P05LogDown)) + ((q11EdgeS002G032082P05LogK : Rat) * L2.hi)) = N3.frac (29297084938863255563921479237232520933383207440395242829093148918824854189440066627746951387788790812807274992482069027722474324944423715304619643683093042692028418274906659) (34705142241261237583780074421290972955963265938089821783069937174629813695423402501702185645424691776595960072312360325796530579031784774876628569817088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (34705142241261237583780074421290972955963265938089821783069937174629813695423402501702185645424691776595960072312360325796530579031784774876628569817088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (928176156900 : Int) * 34705142241261237583780074421290972955963265938089821783069937174629813695423402501702185645424691776595960072312360325796530579031784774876628569817088000000000000000000000 ≤ (29297084938835762335250117597163189215578260612717310592137535729829326397101771322275026639525013525258649800640147191579854234041322863647920151698477813162551264802745821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29334334101896572202473199400124787418673186078348566901658169557893102935750047277274319057682549741053421864344765760526857364969605789298115702670339648314673202091524096 rfl
  have hInt114 : (29297084938835762335250117597163189215578260612717310592137535729829326397101771322275026639525013525258649800640147191579854234041322863647920151698477813162551264802745821 : Int) * 1099511627776 < ((928176156900 : Int)+1) * 34705142241261237583780074421290972955963265938089821783069937174629813695423402501702185645424691776595960072312360325796530579031784774876628569817088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5370808139364665381306875021166185537290079859741254881411767616736710759673355224427866587742142035542538207967594565269673214062178985578512867146748351685326797908475903 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogP6) / ((1 : Rat) - (q11EdgeS002G032082P05LogY ^ 2))))) + ((q11EdgeS002G032082P05LogK : Rat) * L2.lo))) = N3.frac (928176156900) 1099511627776 := root129_rdn_cert (928176156900 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (34705142241261237583780074421290972955963265938089821783069937174629813695423402501702185645424691776595960072312360325796530579031784774876628569817088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((928176156902 : Int)-1) * 34705142241261237583780074421290972955963265938089821783069937174629813695423402501702185645424691776595960072312360325796530579031784774876628569817088000000000000000000000 < (29297084938863255563921479237232520933383207440395242829093148918824854189440066627746951387788790812807274992482069027722474324944423715304619643683093042692028418274906659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24858316469901965245689067519057182628000564269149945211275325721390061820741784606856928663184759397489215525363370473159834076887385782098042901848539236693206491551760383 rfl
  have hInt118 : (29297084938863255563921479237232520933383207440395242829093148918824854189440066627746951387788790812807274992482069027722474324944423715304619643683093042692028418274906659 : Int) * 1099511627776 ≤ (928176156902 : Int) * 34705142241261237583780074421290972955963265938089821783069937174629813695423402501702185645424691776595960072312360325796530579031784774876628569817088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9846825771359272338091006902233790327962701668939876571794611453239751874681617894845256982239932379106744546948989852636696502144398992778585667968548763306793508448239616 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogP6) / ((1 : Rat) - (q11EdgeS002G032082P05LogY ^ 2))))) + ((q11EdgeS002G032082P05LogUp - q11EdgeS002G032082P05LogDown) / q11EdgeS002G032082P05LogDown)) + ((q11EdgeS002G032082P05LogK : Rat) * L2.hi))) = N3.frac (928176156902) 1099511627776 := root129_rup_cert (928176156902 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G032082P05LogPositive.lo = N3.frac (232044039225) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G032082P05LogPositive.hi = N3.frac (464088078451) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (928176156900 : Int) * 274877906944 = (232044039225 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogP6) / ((1 : Rat) - (q11EdgeS002G032082P05LogY ^ 2))))) + ((q11EdgeS002G032082P05LogK : Rat) * L2.lo))) = q11EdgeS002G032082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (928176156902 : Int) * 549755813888 = (464088078451 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082P05LogY * q11EdgeS002G032082P05LogP6) / ((1 : Rat) - (q11EdgeS002G032082P05LogY ^ 2))))) + ((q11EdgeS002G032082P05LogUp - q11EdgeS002G032082P05LogDown) / q11EdgeS002G032082P05LogDown)) + ((q11EdgeS002G032082P05LogK : Rat) * L2.hi))) = q11EdgeS002G032082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G032082P05LogValue : QI := ⟨((232044039225 : Rat) / 274877906944), ((464088078451 : Rat) / 549755813888)⟩
theorem q11EdgeS002G032082P05LogValue_exact : logI q11EdgeS002G032082P05LogArgument = q11EdgeS002G032082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G032082P05LogArgument q11EdgeS002G032082P05LogK q11EdgeS002G032082P05LogPositive q11EdgeS002G032082P05LogValue q11EdgeS002G032082P05LogK_exact q11EdgeS002G032082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P05LogArgument = N3.frac (14756179844454833415817537824793840481908889) (6343880646377616652372668588474310506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6343880646377616652372668588474310506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6343880646377616652372668588474310506249999 rfl
  have hInt7 : (0 : Int) * 6343880646377616652372668588474310506250000 < (14756179844454833415817537824793840481908889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14756179844454833415817537824793840481908888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G032082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082P05LogPositive.lo = N3.frac (232044039225) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G032082P05LogPositive.hi = N3.frac (464088078451) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G032082P05LogValue.lo = N3.frac (232044039225) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G032082P05LogValue.hi = N3.frac (464088078451) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (232044039225 : Int) * 274877906944 = (232044039225 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G032082P05LogPositive.lo = q11EdgeS002G032082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (464088078451 : Int) * 549755813888 = (464088078451 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G032082P05LogPositive.hi = q11EdgeS002G032082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G032082P05AtanMagnitude : Rat := ((3809322459837293803333 : Rat) / 495219387175000000000)
def q11EdgeS002G032082P05AtanReduced : Rat := ((495219387175000000000 : Rat) / 3809322459837293803333)
def q11EdgeS002G032082P05AtanRatio : Rat := ((-1828444911137293803333 : Rat) / 15732509226524175213332)
def q11EdgeS002G032082P05AtanDown : Rat := ((-7986633011 : Rat) / 68719476736)
def q11EdgeS002G032082P05AtanUp : Rat := ((-127786128175 : Rat) / 1099511627776)
def q11EdgeS002G032082P05AtanIndex : Nat := 1
theorem q11EdgeS002G032082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G032082P05AtanArgument = q11EdgeS002G032082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G032082P05AtanArgument = N3.frac (3809322459837293803333) (495219387175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (495219387175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495219387174999999999 rfl
  have hInt5 : (0 : Int) * 495219387175000000000 ≤ (3809322459837293803333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3809322459837293803333 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G032082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G032082P05AtanMagnitude = N3.frac (3809322459837293803333) (495219387175000000000) := rfl
  have hInt8 : (495219387175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (495219387175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3809322459837293803333 : Int) * 495219387175000000000 = (3809322459837293803333 : Int) * 495219387175000000000 := rfl
  have hBridge11 : q11EdgeS002G032082P05AtanArgument = q11EdgeS002G032082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G032082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G032082P05AtanMagnitude = q11EdgeS002G032082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G032082P05AtanMagnitude = N3.frac (3809322459837293803333) (495219387175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (495219387175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495219387174999999999 rfl
  have hInt5 : (1 : Int) * 495219387175000000000 < (3809322459837293803333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3314103072662293803332 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G032082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (495219387175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3809322459837293803333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3809322459837293803333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 495219387175000000000 * (3809322459837293803333 : Int) = (495219387175000000000 : Int) * 1 * (3809322459837293803333 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G032082P05AtanMagnitude) = N3.frac (495219387175000000000) (3809322459837293803333) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G032082P05AtanReduced = N3.frac (495219387175000000000) (3809322459837293803333) := rfl
  have hInt14 : (3809322459837293803333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3809322459837293803333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (495219387175000000000 : Int) * 3809322459837293803333 = (495219387175000000000 : Int) * 3809322459837293803333 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G032082P05AtanMagnitude) = q11EdgeS002G032082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G032082P05AtanIndex_exact : atIdx q11EdgeS002G032082P05AtanReduced = q11EdgeS002G032082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G032082P05AtanReduced = N3.frac (495219387175000000000) (3809322459837293803333) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3809322459837293803333 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3809322459837293803332 rfl
  have hInt12 : (1 : Int) * 3809322459837293803333 ≤ (495219387175000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152432637562706196667 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G032082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3809322459837293803333 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3809322459837293803332 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (495219387175000000000 : Int) * 8 < (3 : Int) * 3809322459837293803333 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7466212282111881409998 rfl
  have hBridge25 : q11EdgeS002G032082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G032082P05AtanIndex]
theorem q11EdgeS002G032082P05AtanRatio_exact : (q11EdgeS002G032082P05AtanReduced - (q11EdgeS002G032082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G032082P05AtanReduced * ((q11EdgeS002G032082P05AtanIndex : Rat) / 4)) = q11EdgeS002G032082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G032082P05AtanReduced = N3.frac (495219387175000000000) (3809322459837293803333) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G032082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G032082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G032082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G032082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3809322459837293803333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15237289839349175213332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((495219387175000000000 : Int) * 4 - (1 : Int) * 3809322459837293803333) * (15237289839349175213332 : Int) = (-1828444911137293803333 : Int) * 3809322459837293803333 * 4 := rfl
  have hBridge16 : (q11EdgeS002G032082P05AtanReduced - ((q11EdgeS002G032082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1828444911137293803333) (15237289839349175213332) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3809322459837293803333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3809322459837293803333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (495219387175000000000 : Int) * (1 : Int) * (3809322459837293803333 : Int) = (123804846793750000000 : Int) * 3809322459837293803333 * 4 := rfl
  have hBridge22 : (q11EdgeS002G032082P05AtanReduced * ((q11EdgeS002G032082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (123804846793750000000) (3809322459837293803333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3809322459837293803333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3809322459837293803333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3809322459837293803333 + (123804846793750000000 : Int) * 1) * (3809322459837293803333 : Int) = (3933127306631043803333 : Int) * 1 * 3809322459837293803333 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G032082P05AtanReduced * ((q11EdgeS002G032082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3933127306631043803333) (3809322459837293803333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15237289839349175213332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3809322459837293803333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15732509226524175213332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3933127306631043803333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1828444911137293803333 : Int) * 3809322459837293803333 * (15732509226524175213332 : Int) = (-1828444911137293803333 : Int) * 15237289839349175213332 * (3933127306631043803333 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082P05AtanReduced - ((q11EdgeS002G032082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082P05AtanReduced * ((q11EdgeS002G032082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1828444911137293803333) (15732509226524175213332) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G032082P05AtanRatio = N3.frac (-1828444911137293803333) (15732509226524175213332) := rfl
  have hInt35 : (15732509226524175213332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15732509226524175213332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1828444911137293803333 : Int) * 15732509226524175213332 = (-1828444911137293803333 : Int) * 15732509226524175213332 := rfl
  have hBridge38 : ((q11EdgeS002G032082P05AtanReduced - ((q11EdgeS002G032082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082P05AtanReduced * ((q11EdgeS002G032082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G032082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G032082P05AtanDown_exact : rdn q11EdgeS002G032082P05AtanRatio = q11EdgeS002G032082P05AtanDown := by
  have hBridge1 : q11EdgeS002G032082P05AtanRatio = N3.frac (-1828444911137293803333) (15732509226524175213332) := rfl
  have hInt2 : 0 < (15732509226524175213332 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-127786128176 : Int) * 15732509226524175213332 ≤ (-1828444911137293803333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7411291651300251865024 rfl
  have hInt4 : (-1828444911137293803333 : Int) * 1099511627776 < ((-127786128176 : Int)+1) * 15732509226524175213332 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8321217575223923348307 rfl
  have hBridge5 : (rdn q11EdgeS002G032082P05AtanRatio) = N3.frac (-127786128176) 1099511627776 := root129_rdn_cert (-127786128176 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082P05AtanDown = N3.frac (-7986633011) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-127786128176 : Int) * 68719476736 = (-7986633011 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G032082P05AtanRatio) = q11EdgeS002G032082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G032082P05AtanUp_exact : rup q11EdgeS002G032082P05AtanRatio = q11EdgeS002G032082P05AtanUp := by
  have hBridge1 : q11EdgeS002G032082P05AtanRatio = N3.frac (-1828444911137293803333) (15732509226524175213332) := rfl
  have hInt2 : 0 < (15732509226524175213332 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-127786128175 : Int)-1) * 15732509226524175213332 < (-1828444911137293803333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7411291651300251865023 rfl
  have hInt4 : (-1828444911137293803333 : Int) * 1099511627776 ≤ (-127786128175 : Int) * 15732509226524175213332 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8321217575223923348308 rfl
  have hBridge5 : (rup q11EdgeS002G032082P05AtanRatio) = N3.frac (-127786128175) 1099511627776 := root129_rup_cert (-127786128175 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082P05AtanUp = N3.frac (-127786128175) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-127786128175 : Int) * 1099511627776 = (-127786128175 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G032082P05AtanRatio) = q11EdgeS002G032082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G032082P05AtanH0 : Rat := ((1157336395237713845607186516722627801685012386893153853812174704127948706111569300147990084292017979967033793579 : Rat) / (495 * 2 ^ 360))
def q11EdgeS002G032082P05AtanH1 : Rat := ((81399652865129877686582926127896592040022801247991533527542995821881500363388125800451021 : Rat) / (495 * 2 ^ 288))
def q11EdgeS002G032082P05AtanH2 : Rat := ((10326372147695322646877186591220832583853503227807602289736988044539 : Rat) / (495 * 2 ^ 216))
def q11EdgeS002G032082P05AtanH3 : Rat := ((2184835983858843678069647171399006762466581935 : Rat) / (693 * 2 ^ 144))
def q11EdgeS002G032082P05AtanH4 : Rat := ((51371954549894543015567 : Rat) / (99 * 2 ^ 72))
def q11EdgeS002G032082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082P05AtanP1 : Rat := ((63786306852394926121 : Rat) / (1 * 2 ^ 72))
def q11EdgeS002G032082P05AtanP2 : Rat := ((4068692941867883907380108128825048106641 : Rat) / (1 * 2 ^ 144))
def q11EdgeS002G032082P05AtanP3 : Rat := ((259526896478158274081132286392194014129741889540526124469561 : Rat) / (1 * 2 ^ 216))
def q11EdgeS002G032082P05AtanP4 : Rat := ((16554262255205535736883109971823747815950070172469966820105214134367898908302881 : Rat) / (1 * 2 ^ 288))
def q11EdgeS002G032082P05AtanP5 : Rat := ((1055935251925559547420343021005104775500444767952737249484381236685221215853483665124416803486454601 : Rat) / (1 * 2 ^ 360))
def q11EdgeS002G032082P05AtanP6 : Rat := ((67354209995584681566622363977745526294256909381298200514923539977825835739820113449599580992936425515541350843615532721 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS002G032082P05AtanH6_exact : hsum (-q11EdgeS002G032082P05AtanDown ^ 2) 6 0 = q11EdgeS002G032082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G032082P05AtanDown = N3.frac (-7986633011) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7986633011 : Int) * (-7986633011 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (63786306852394926121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P05AtanDown ^ 2) = (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) := pow_two q11EdgeS002G032082P05AtanDown
  have hBridge8 : (q11EdgeS002G032082P05AtanDown ^ 2) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P05AtanDown ^ 2)) = N3.frac (-63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G032082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G032082P05AtanH5_exact : hsum (-q11EdgeS002G032082P05AtanDown ^ 2) 5 1 = q11EdgeS002G032082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G032082P05AtanDown = N3.frac (-7986633011) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7986633011 : Int) * (-7986633011 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (63786306852394926121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P05AtanDown ^ 2) = (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) := pow_two q11EdgeS002G032082P05AtanDown
  have hBridge8 : (q11EdgeS002G032082P05AtanDown ^ 2) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P05AtanDown ^ 2)) = N3.frac (-63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-63786306852394926121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P05AtanDown ^ 2)) * q11EdgeS002G032082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082P05AtanDown ^ 2)) * q11EdgeS002G032082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082P05AtanDown ^ 2)) * q11EdgeS002G032082P05AtanH6)) = q11EdgeS002G032082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P05AtanDown ^ 2) 5 0 q11EdgeS002G032082P05AtanH6 q11EdgeS002G032082P05AtanH5 q11EdgeS002G032082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f95adcf4c5df70db : q11EdgeS002G032082P05AtanH4 = N3.frac (51371954549894543015567) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G032082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P05AtanH4_exact : hsum (-q11EdgeS002G032082P05AtanDown ^ 2) 4 2 = q11EdgeS002G032082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G032082P05AtanDown = N3.frac (-7986633011) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7986633011 : Int) * (-7986633011 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (63786306852394926121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P05AtanDown ^ 2) = (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) := pow_two q11EdgeS002G032082P05AtanDown
  have hBridge8 : (q11EdgeS002G032082P05AtanDown ^ 2) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P05AtanDown ^ 2)) = N3.frac (-63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P05AtanH4 = N3.frac (51371954549894543015567) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_f95adcf4c5df70db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-63786306852394926121 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-63786306852394926121 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P05AtanDown ^ 2)) * q11EdgeS002G032082P05AtanH5) = N3.frac (-63786306852394926121) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-63786306852394926121 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51371954549894543015567 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082P05AtanDown ^ 2)) * q11EdgeS002G032082P05AtanH5)) = N3.frac (51371954549894543015567) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51371954549894543015567 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51371954549894543015567 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082P05AtanDown ^ 2)) * q11EdgeS002G032082P05AtanH5)) = q11EdgeS002G032082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P05AtanDown ^ 2) 4 1 q11EdgeS002G032082P05AtanH5 q11EdgeS002G032082P05AtanH4 q11EdgeS002G032082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6146129e41d7a1c9 : q11EdgeS002G032082P05AtanH3 = N3.frac (2184835983858843678069647171399006762466581935) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G032082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P05AtanH3_exact : hsum (-q11EdgeS002G032082P05AtanDown ^ 2) 3 3 = q11EdgeS002G032082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G032082P05AtanDown = N3.frac (-7986633011) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7986633011 : Int) * (-7986633011 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (63786306852394926121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P05AtanDown ^ 2) = (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) := pow_two q11EdgeS002G032082P05AtanDown
  have hBridge8 : (q11EdgeS002G032082P05AtanDown ^ 2) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P05AtanDown ^ 2)) = N3.frac (-63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P05AtanH3 = N3.frac (2184835983858843678069647171399006762466581935) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_6146129e41d7a1c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P05AtanH4 = N3.frac (51371954549894543015567) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_f95adcf4c5df70db
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-63786306852394926121 : Int) * (51371954549894543015567 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-3276827256526858991769848227597289517925607 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P05AtanDown ^ 2)) * q11EdgeS002G032082P05AtanH4) = N3.frac (-3276827256526858991769848227597289517925607) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-3276827256526858991769848227597289517925607 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2184835983858843678069647171399006762466581935 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082P05AtanDown ^ 2)) * q11EdgeS002G032082P05AtanH4)) = N3.frac (2184835983858843678069647171399006762466581935) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2184835983858843678069647171399006762466581935 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2184835983858843678069647171399006762466581935 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082P05AtanDown ^ 2)) * q11EdgeS002G032082P05AtanH4)) = q11EdgeS002G032082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P05AtanDown ^ 2) 3 2 q11EdgeS002G032082P05AtanH4 q11EdgeS002G032082P05AtanH3 q11EdgeS002G032082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8f31caadfaf3d7af : q11EdgeS002G032082P05AtanH2 = N3.frac (10326372147695322646877186591220832583853503227807602289736988044539) (((495 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G032082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P05AtanH2_exact : hsum (-q11EdgeS002G032082P05AtanDown ^ 2) 2 4 = q11EdgeS002G032082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G032082P05AtanDown = N3.frac (-7986633011) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7986633011 : Int) * (-7986633011 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (63786306852394926121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P05AtanDown ^ 2) = (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) := pow_two q11EdgeS002G032082P05AtanDown
  have hBridge8 : (q11EdgeS002G032082P05AtanDown ^ 2) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P05AtanDown ^ 2)) = N3.frac (-63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P05AtanH2 = N3.frac (10326372147695322646877186591220832583853503227807602289736988044539) (((495 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_8f31caadfaf3d7af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P05AtanH3 = N3.frac (2184835983858843678069647171399006762466581935) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_6146129e41d7a1c9
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-63786306852394926121 : Int) * (2184835983858843678069647171399006762466581935 : Int) * (((99 * 2 ^ 216 : Nat) : Int) : Int) = (-19908945498367767243339629892508043143422243369351944887959746305 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P05AtanDown ^ 2)) * q11EdgeS002G032082P05AtanH3) = N3.frac (-19908945498367767243339629892508043143422243369351944887959746305) (((99 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 216 : Nat) : Int) + (-19908945498367767243339629892508043143422243369351944887959746305 : Int) * 5) * (((495 * 2 ^ 216 : Nat) : Int) : Int) = (10326372147695322646877186591220832583853503227807602289736988044539 : Int) * 5 * ((99 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082P05AtanDown ^ 2)) * q11EdgeS002G032082P05AtanH3)) = N3.frac (10326372147695322646877186591220832583853503227807602289736988044539) (((495 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (10326372147695322646877186591220832583853503227807602289736988044539 : Int) * ((495 * 2 ^ 216 : Nat) : Int) = (10326372147695322646877186591220832583853503227807602289736988044539 : Int) * ((495 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082P05AtanDown ^ 2)) * q11EdgeS002G032082P05AtanH3)) = q11EdgeS002G032082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P05AtanDown ^ 2) 2 3 q11EdgeS002G032082P05AtanH3 q11EdgeS002G032082P05AtanH2 q11EdgeS002G032082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c61b4649a42b8776 : q11EdgeS002G032082P05AtanH1 = N3.frac (81399652865129877686582926127896592040022801247991533527542995821881500363388125800451021) (((495 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G032082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P05AtanH1_exact : hsum (-q11EdgeS002G032082P05AtanDown ^ 2) 1 5 = q11EdgeS002G032082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G032082P05AtanDown = N3.frac (-7986633011) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7986633011 : Int) * (-7986633011 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (63786306852394926121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P05AtanDown ^ 2) = (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) := pow_two q11EdgeS002G032082P05AtanDown
  have hBridge8 : (q11EdgeS002G032082P05AtanDown ^ 2) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P05AtanDown ^ 2)) = N3.frac (-63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P05AtanH1 = N3.frac (81399652865129877686582926127896592040022801247991533527542995821881500363388125800451021) (((495 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_c61b4649a42b8776
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P05AtanH2 = N3.frac (10326372147695322646877186591220832583853503227807602289736988044539) (((495 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_8f31caadfaf3d7af
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-63786306852394926121 : Int) * (10326372147695322646877186591220832583853503227807602289736988044539 : Int) * (((495 * 2 ^ 288 : Nat) : Int) : Int) = (-658681142484918269055144816328846576552463633570839850133560365489816643679881162503219 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((495 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P05AtanDown ^ 2)) * q11EdgeS002G032082P05AtanH2) = N3.frac (-658681142484918269055144816328846576552463633570839850133560365489816643679881162503219) (((495 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 288 : Nat) : Int) + (-658681142484918269055144816328846576552463633570839850133560365489816643679881162503219 : Int) * 3) * (((495 * 2 ^ 288 : Nat) : Int) : Int) = (81399652865129877686582926127896592040022801247991533527542995821881500363388125800451021 : Int) * 3 * ((495 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082P05AtanDown ^ 2)) * q11EdgeS002G032082P05AtanH2)) = N3.frac (81399652865129877686582926127896592040022801247991533527542995821881500363388125800451021) (((495 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (81399652865129877686582926127896592040022801247991533527542995821881500363388125800451021 : Int) * ((495 * 2 ^ 288 : Nat) : Int) = (81399652865129877686582926127896592040022801247991533527542995821881500363388125800451021 : Int) * ((495 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082P05AtanDown ^ 2)) * q11EdgeS002G032082P05AtanH2)) = q11EdgeS002G032082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P05AtanDown ^ 2) 1 4 q11EdgeS002G032082P05AtanH2 q11EdgeS002G032082P05AtanH1 q11EdgeS002G032082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_57757f3dcb4bbccb : q11EdgeS002G032082P05AtanH0 = N3.frac (1157336395237713845607186516722627801685012386893153853812174704127948706111569300147990084292017979967033793579) (((495 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G032082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P05AtanH0_exact : hsum (-q11EdgeS002G032082P05AtanDown ^ 2) 0 6 = q11EdgeS002G032082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G032082P05AtanDown = N3.frac (-7986633011) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7986633011 : Int) * (-7986633011 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (63786306852394926121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P05AtanDown ^ 2) = (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) := pow_two q11EdgeS002G032082P05AtanDown
  have hBridge8 : (q11EdgeS002G032082P05AtanDown ^ 2) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P05AtanDown ^ 2)) = N3.frac (-63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P05AtanH0 = N3.frac (1157336395237713845607186516722627801685012386893153853812174704127948706111569300147990084292017979967033793579) (((495 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_57757f3dcb4bbccb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P05AtanH1 = N3.frac (81399652865129877686582926127896592040022801247991533527542995821881500363388125800451021) (((495 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_c61b4649a42b8776
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-63786306852394926121 : Int) * (81399652865129877686582926127896592040022801247991533527542995821881500363388125800451021 : Int) * (((495 * 2 ^ 360 : Nat) : Int) : Int) = (-5192183235333602198106378688094026865950474816464482187934326780494761320161879366540919908442528033774019541 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((495 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P05AtanDown ^ 2)) * q11EdgeS002G032082P05AtanH1) = N3.frac (-5192183235333602198106378688094026865950474816464482187934326780494761320161879366540919908442528033774019541) (((495 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 360 : Nat) : Int) + (-5192183235333602198106378688094026865950474816464482187934326780494761320161879366540919908442528033774019541 : Int) * 1) * (((495 * 2 ^ 360 : Nat) : Int) : Int) = (1157336395237713845607186516722627801685012386893153853812174704127948706111569300147990084292017979967033793579 : Int) * 1 * ((495 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082P05AtanDown ^ 2)) * q11EdgeS002G032082P05AtanH1)) = N3.frac (1157336395237713845607186516722627801685012386893153853812174704127948706111569300147990084292017979967033793579) (((495 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1157336395237713845607186516722627801685012386893153853812174704127948706111569300147990084292017979967033793579 : Int) * ((495 * 2 ^ 360 : Nat) : Int) = (1157336395237713845607186516722627801685012386893153853812174704127948706111569300147990084292017979967033793579 : Int) * ((495 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082P05AtanDown ^ 2)) * q11EdgeS002G032082P05AtanH1)) = q11EdgeS002G032082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P05AtanDown ^ 2) 0 5 q11EdgeS002G032082P05AtanH1 q11EdgeS002G032082P05AtanH0 q11EdgeS002G032082P05AtanH1_exact hBridge33
theorem q11EdgeS002G032082P05AtanP0_exact : (q11EdgeS002G032082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G032082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G032082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6a5fab39d5892a14 : q11EdgeS002G032082P05AtanP1 = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G032082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P05AtanP1_exact : (q11EdgeS002G032082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G032082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G032082P05AtanP1 = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_6a5fab39d5892a14
  have hBridge2 : q11EdgeS002G032082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082P05AtanDown = N3.frac (-7986633011) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7986633011 : Int) * (-7986633011 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (63786306852394926121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P05AtanDown ^ 2) = (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) := pow_two q11EdgeS002G032082P05AtanDown
  have hBridge10 : (q11EdgeS002G032082P05AtanDown ^ 2) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (63786306852394926121 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (63786306852394926121 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P05AtanP0 * (q11EdgeS002G032082P05AtanDown ^ 2)) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63786306852394926121 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (63786306852394926121 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P05AtanP0 * (q11EdgeS002G032082P05AtanDown ^ 2)) = q11EdgeS002G032082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P05AtanDown ^ 2) 0 q11EdgeS002G032082P05AtanP0 q11EdgeS002G032082P05AtanP1 q11EdgeS002G032082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_89b80a638e0850cd : q11EdgeS002G032082P05AtanP2 = N3.frac (4068692941867883907380108128825048106641) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G032082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P05AtanP2_exact : (q11EdgeS002G032082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G032082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G032082P05AtanP2 = N3.frac (4068692941867883907380108128825048106641) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_89b80a638e0850cd
  have hBridge2 : q11EdgeS002G032082P05AtanP1 = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_6a5fab39d5892a14
  have hBridge3 : q11EdgeS002G032082P05AtanDown = N3.frac (-7986633011) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7986633011 : Int) * (-7986633011 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (63786306852394926121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P05AtanDown ^ 2) = (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) := pow_two q11EdgeS002G032082P05AtanDown
  have hBridge10 : (q11EdgeS002G032082P05AtanDown ^ 2) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63786306852394926121 : Int) * (63786306852394926121 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (4068692941867883907380108128825048106641 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P05AtanP1 * (q11EdgeS002G032082P05AtanDown ^ 2)) = N3.frac (4068692941867883907380108128825048106641) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4068692941867883907380108128825048106641 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (4068692941867883907380108128825048106641 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P05AtanP1 * (q11EdgeS002G032082P05AtanDown ^ 2)) = q11EdgeS002G032082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P05AtanDown ^ 2) 1 q11EdgeS002G032082P05AtanP1 q11EdgeS002G032082P05AtanP2 q11EdgeS002G032082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_38e5acacfca30a1f : q11EdgeS002G032082P05AtanP3 = N3.frac (259526896478158274081132286392194014129741889540526124469561) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G032082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P05AtanP3_exact : (q11EdgeS002G032082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G032082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G032082P05AtanP3 = N3.frac (259526896478158274081132286392194014129741889540526124469561) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_38e5acacfca30a1f
  have hBridge2 : q11EdgeS002G032082P05AtanP2 = N3.frac (4068692941867883907380108128825048106641) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_89b80a638e0850cd
  have hBridge3 : q11EdgeS002G032082P05AtanDown = N3.frac (-7986633011) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7986633011 : Int) * (-7986633011 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (63786306852394926121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P05AtanDown ^ 2) = (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) := pow_two q11EdgeS002G032082P05AtanDown
  have hBridge10 : (q11EdgeS002G032082P05AtanDown ^ 2) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4068692941867883907380108128825048106641 : Int) * (63786306852394926121 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (259526896478158274081132286392194014129741889540526124469561 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P05AtanP2 * (q11EdgeS002G032082P05AtanDown ^ 2)) = N3.frac (259526896478158274081132286392194014129741889540526124469561) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (259526896478158274081132286392194014129741889540526124469561 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (259526896478158274081132286392194014129741889540526124469561 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P05AtanP2 * (q11EdgeS002G032082P05AtanDown ^ 2)) = q11EdgeS002G032082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P05AtanDown ^ 2) 2 q11EdgeS002G032082P05AtanP2 q11EdgeS002G032082P05AtanP3 q11EdgeS002G032082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b000889437dad4f9 : q11EdgeS002G032082P05AtanP4 = N3.frac (16554262255205535736883109971823747815950070172469966820105214134367898908302881) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G032082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P05AtanP4_exact : (q11EdgeS002G032082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G032082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G032082P05AtanP4 = N3.frac (16554262255205535736883109971823747815950070172469966820105214134367898908302881) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_b000889437dad4f9
  have hBridge2 : q11EdgeS002G032082P05AtanP3 = N3.frac (259526896478158274081132286392194014129741889540526124469561) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_38e5acacfca30a1f
  have hBridge3 : q11EdgeS002G032082P05AtanDown = N3.frac (-7986633011) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7986633011 : Int) * (-7986633011 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (63786306852394926121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P05AtanDown ^ 2) = (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) := pow_two q11EdgeS002G032082P05AtanDown
  have hBridge10 : (q11EdgeS002G032082P05AtanDown ^ 2) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (259526896478158274081132286392194014129741889540526124469561 : Int) * (63786306852394926121 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (16554262255205535736883109971823747815950070172469966820105214134367898908302881 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P05AtanP3 * (q11EdgeS002G032082P05AtanDown ^ 2)) = N3.frac (16554262255205535736883109971823747815950070172469966820105214134367898908302881) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16554262255205535736883109971823747815950070172469966820105214134367898908302881 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (16554262255205535736883109971823747815950070172469966820105214134367898908302881 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P05AtanP3 * (q11EdgeS002G032082P05AtanDown ^ 2)) = q11EdgeS002G032082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P05AtanDown ^ 2) 3 q11EdgeS002G032082P05AtanP3 q11EdgeS002G032082P05AtanP4 q11EdgeS002G032082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1d35674f4170688a : q11EdgeS002G032082P05AtanP5 = N3.frac (1055935251925559547420343021005104775500444767952737249484381236685221215853483665124416803486454601) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G032082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P05AtanP5_exact : (q11EdgeS002G032082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G032082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G032082P05AtanP5 = N3.frac (1055935251925559547420343021005104775500444767952737249484381236685221215853483665124416803486454601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_1d35674f4170688a
  have hBridge2 : q11EdgeS002G032082P05AtanP4 = N3.frac (16554262255205535736883109971823747815950070172469966820105214134367898908302881) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_b000889437dad4f9
  have hBridge3 : q11EdgeS002G032082P05AtanDown = N3.frac (-7986633011) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7986633011 : Int) * (-7986633011 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (63786306852394926121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P05AtanDown ^ 2) = (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) := pow_two q11EdgeS002G032082P05AtanDown
  have hBridge10 : (q11EdgeS002G032082P05AtanDown ^ 2) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16554262255205535736883109971823747815950070172469966820105214134367898908302881 : Int) * (63786306852394926121 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (1055935251925559547420343021005104775500444767952737249484381236685221215853483665124416803486454601 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P05AtanP4 * (q11EdgeS002G032082P05AtanDown ^ 2)) = N3.frac (1055935251925559547420343021005104775500444767952737249484381236685221215853483665124416803486454601) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1055935251925559547420343021005104775500444767952737249484381236685221215853483665124416803486454601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (1055935251925559547420343021005104775500444767952737249484381236685221215853483665124416803486454601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P05AtanP4 * (q11EdgeS002G032082P05AtanDown ^ 2)) = q11EdgeS002G032082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P05AtanDown ^ 2) 4 q11EdgeS002G032082P05AtanP4 q11EdgeS002G032082P05AtanP5 q11EdgeS002G032082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_643faf8a173e2e43 : q11EdgeS002G032082P05AtanP6 = N3.frac (67354209995584681566622363977745526294256909381298200514923539977825835739820113449599580992936425515541350843615532721) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS002G032082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P05AtanP6_exact : (q11EdgeS002G032082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G032082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G032082P05AtanP6 = N3.frac (67354209995584681566622363977745526294256909381298200514923539977825835739820113449599580992936425515541350843615532721) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_643faf8a173e2e43
  have hBridge2 : q11EdgeS002G032082P05AtanP5 = N3.frac (1055935251925559547420343021005104775500444767952737249484381236685221215853483665124416803486454601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_1d35674f4170688a
  have hBridge3 : q11EdgeS002G032082P05AtanDown = N3.frac (-7986633011) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7986633011 : Int) * (-7986633011 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (63786306852394926121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P05AtanDown ^ 2) = (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanDown) := pow_two q11EdgeS002G032082P05AtanDown
  have hBridge10 : (q11EdgeS002G032082P05AtanDown ^ 2) = N3.frac (63786306852394926121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1055935251925559547420343021005104775500444767952737249484381236685221215853483665124416803486454601 : Int) * (63786306852394926121 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (67354209995584681566622363977745526294256909381298200514923539977825835739820113449599580992936425515541350843615532721 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P05AtanP5 * (q11EdgeS002G032082P05AtanDown ^ 2)) = N3.frac (67354209995584681566622363977745526294256909381298200514923539977825835739820113449599580992936425515541350843615532721) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67354209995584681566622363977745526294256909381298200514923539977825835739820113449599580992936425515541350843615532721 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (67354209995584681566622363977745526294256909381298200514923539977825835739820113449599580992936425515541350843615532721 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P05AtanP5 * (q11EdgeS002G032082P05AtanDown ^ 2)) = q11EdgeS002G032082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P05AtanDown ^ 2) 5 q11EdgeS002G032082P05AtanP5 q11EdgeS002G032082P05AtanP6 q11EdgeS002G032082P05AtanP5_exact hBridge19
def q11EdgeS002G032082P05AtanSeries : QI := ⟨((-567448405198648300411527723574072169154122030452537383648383493706238417581110146923379715398337401546503375529417984227077262999704045737628557 : Rat) / (6435 * 2 ^ 468)), ((-567448405193655214017700105514499945061145480051871327578514932114608196868693771686996387361246288993376286311445508522721784016424513200827507 : Rat) / (6435 * 2 ^ 468))⟩
def q11EdgeS002G032082P05AtanShifted : QI := ⟨((60465499485624769032093963286965022063991258318399995463109780374614103839237526464900365259973885038136531678649829839584090046310602230103163539584264971267 : Rat) / (613689422607421875 * 2 ^ 468)), ((60465499486100946858368494887369893922245172873668502355534930202237274703764054003763484135711549806342415055491319115358706201130456497682702199871014689789 : Rat) / (613689422607421875 * 2 ^ 468))⟩
def q11EdgeS002G032082P05AtanPositive : QI := ⟨((674228488017264297964861657279694340909988390931000118515702361994640700933652188388674744879999746325864080718886883601919798744637462184147352316429726655491 : Rat) / (613689422607421875 * 2 ^ 468)), ((674228488017740475793474792475520327938584754838148279997410352900275317657134410643401570665242268912371983801399907149886168312725477879228038557456544029693 : Rat) / (613689422607421875 * 2 ^ 468))⟩
def q11EdgeS002G032082P05AtanValue : QI := ⟨((396241834125 : Rat) / 274877906944), ((792483668251 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_95eeab9430fb817d : q11EdgeS002G032082P05AtanSeries.lo = N3.frac (-567448405198648300411527723574072169154122030452537383648383493706238417581110146923379715398337401546503375529417984227077262999704045737628557) (((6435 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G032082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6df795b8d7daddc0 : q11EdgeS002G032082P05AtanSeries.hi = N3.frac (-567448405193655214017700105514499945061145480051871327578514932114608196868693771686996387361246288993376286311445508522721784016424513200827507) (((6435 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G032082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P05AtanSeries_exact : atser q11EdgeS002G032082P05AtanRatio = q11EdgeS002G032082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G032082P05AtanRatio q11EdgeS002G032082P05AtanDown q11EdgeS002G032082P05AtanUp q11EdgeS002G032082P05AtanH0 q11EdgeS002G032082P05AtanP6 q11EdgeS002G032082P05AtanSeries
    q11EdgeS002G032082P05AtanDown_exact q11EdgeS002G032082P05AtanUp_exact q11EdgeS002G032082P05AtanH0_exact q11EdgeS002G032082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P05AtanDown = N3.frac (-7986633011) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G032082P05AtanUp = N3.frac (-127786128175) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G032082P05AtanH0 = N3.frac (1157336395237713845607186516722627801685012386893153853812174704127948706111569300147990084292017979967033793579) (((495 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_57757f3dcb4bbccb
  have hBridge7 : q11EdgeS002G032082P05AtanP6 = N3.frac (67354209995584681566622363977745526294256909381298200514923539977825835739820113449599580992936425515541350843615532721) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_643faf8a173e2e43
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-7986633011 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7986633010 rfl
  have hBridge11 : q11EdgeS002G032082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-7986633011 : Int) * (1157336395237713845607186516722627801685012386893153853812174704127948706111569300147990084292017979967033793579 : Int) * (((495 * 2 ^ 396 : Nat) : Int) : Int) = (-9243221059037268591498113173291042731603881353104766298758182685687433103945396821576104792507303362610248787550601236369 : Int) * 68719476736 * ((495 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanH0) = N3.frac (-9243221059037268591498113173291042731603881353104766298758182685687433103945396821576104792507303362610248787550601236369) (((495 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G032082P05AtanDown) = N3.frac (7986633011) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7986633011) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7986633011 : Int) * (67354209995584681566622363977745526294256909381298200514923539977825835739820113449599580992936425515541350843615532721 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (537933356980562782045909367915519689659280732179511794267385542527882027728310925278337098289954213846765246183152512221889252931 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G032082P05AtanDown) * q11EdgeS002G032082P05AtanP6) = N3.frac (537933356980562782045909367915519689659280732179511794267385542527882027728310925278337098289954213846765246183152512221889252931) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (537933356980562782045909367915519689659280732179511794267385542527882027728310925278337098289954213846765246183152512221889252931 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (537933356980562782045909367915519689659280732179511794267385542527882027728310925278337098289954213846765246183152512221889252931 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G032082P05AtanDown) * q11EdgeS002G032082P05AtanP6) / (13 : Rat)) = N3.frac (537933356980562782045909367915519689659280732179511794267385542527882027728310925278337098289954213846765246183152512221889252931) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-9243221059037268591498113173291042731603881353104766298758182685687433103945396821576104792507303362610248787550601236369 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (537933356980562782045909367915519689659280732179511794267385542527882027728310925278337098289954213846765246183152512221889252931 : Int) * ((495 * 2 ^ 396 : Nat) : Int)) * (((6435 * 2 ^ 468 : Nat) : Int) : Int) = (-567448405198648300411527723574072169154122030452537383648383493706238417581110146923379715398337401546503375529417984227077262999704045737628557 : Int) * ((495 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanH0) - (((-q11EdgeS002G032082P05AtanDown) * q11EdgeS002G032082P05AtanP6) / (13 : Rat))) = N3.frac (-567448405198648300411527723574072169154122030452537383648383493706238417581110146923379715398337401546503375529417984227077262999704045737628557) (((6435 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-9243221059037268591498113173291042731603881353104766298758182685687433103945396821576104792507303362610248787550601236369 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (537933356980562782045909367915519689659280732179511794267385542527882027728310925278337098289954213846765246183152512221889252931 : Int) * ((495 * 2 ^ 396 : Nat) : Int)) * (((6435 * 2 ^ 468 : Nat) : Int) : Int) = (-567448405198115746388116966419846718879885665959774695723525777029913705894007543715928687582311847819196320857709686633355942012604375377226867 : Int) * ((495 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanH0) + (((-q11EdgeS002G032082P05AtanDown) * q11EdgeS002G032082P05AtanP6) / (13 : Rat))) = N3.frac (-567448405198115746388116966419846718879885665959774695723525777029913705894007543715928687582311847819196320857709686633355942012604375377226867) (((6435 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-127786128175 : Int) * 68719476736 - (-7986633011 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS002G032082P05AtanUp - q11EdgeS002G032082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-567448405198115746388116966419846718879885665959774695723525777029913705894007543715928687582311847819196320857709686633355942012604375377226867 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 468 : Nat) : Int)) * (((6435 * 2 ^ 468 : Nat) : Int) : Int) = (-567448405193655214017700105514499945061145480051871327578514932114608196868693771686996387361246288993376286311445508522721784016424513200827507 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanH0) + (((-q11EdgeS002G032082P05AtanDown) * q11EdgeS002G032082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G032082P05AtanUp - q11EdgeS002G032082P05AtanDown)) = N3.frac (-567448405193655214017700105514499945061145480051871327578514932114608196868693771686996387361246288993376286311445508522721784016424513200827507) (((6435 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G032082P05AtanSeries.lo = N3.frac (-567448405198648300411527723574072169154122030452537383648383493706238417581110146923379715398337401546503375529417984227077262999704045737628557) (((6435 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_95eeab9430fb817d
  have hBridge53 : q11EdgeS002G032082P05AtanSeries.hi = N3.frac (-567448405193655214017700105514499945061145480051871327578514932114608196868693771686996387361246288993376286311445508522721784016424513200827507) (((6435 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6df795b8d7daddc0
  have hInt54 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-567448405198648300411527723574072169154122030452537383648383493706238417581110146923379715398337401546503375529417984227077262999704045737628557 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) = (-567448405198648300411527723574072169154122030452537383648383493706238417581110146923379715398337401546503375529417984227077262999704045737628557 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanH0) - (((-q11EdgeS002G032082P05AtanDown) * q11EdgeS002G032082P05AtanP6) / (13 : Rat))) = q11EdgeS002G032082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-567448405193655214017700105514499945061145480051871327578514932114608196868693771686996387361246288993376286311445508522721784016424513200827507 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) = (-567448405193655214017700105514499945061145480051871327578514932114608196868693771686996387361246288993376286311445508522721784016424513200827507 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G032082P05AtanDown * q11EdgeS002G032082P05AtanH0) + (((-q11EdgeS002G032082P05AtanDown) * q11EdgeS002G032082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G032082P05AtanUp - q11EdgeS002G032082P05AtanDown)) = q11EdgeS002G032082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d3f9d542fe9ff114 : q11EdgeS002G032082P05AtanShifted.lo = N3.frac (60465499485624769032093963286965022063991258318399995463109780374614103839237526464900365259973885038136531678649829839584090046310602230103163539584264971267) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G032082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00f1ef8833f7cd41 : q11EdgeS002G032082P05AtanShifted.hi = N3.frac (60465499486100946858368494887369893922245172873668502355534930202237274703764054003763484135711549806342415055491319115358706201130456497682702199871014689789) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G032082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P05AtanShifted_exact : atanS q11EdgeS002G032082P05AtanReduced = q11EdgeS002G032082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G032082P05AtanReduced q11EdgeS002G032082P05AtanRatio q11EdgeS002G032082P05AtanIndex q11EdgeS002G032082P05AtanSeries q11EdgeS002G032082P05AtanShifted
    q11EdgeS002G032082P05AtanIndex_exact q11EdgeS002G032082P05AtanRatio_exact q11EdgeS002G032082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G032082P05AtanSeries.lo = N3.frac (-567448405198648300411527723574072169154122030452537383648383493706238417581110146923379715398337401546503375529417984227077262999704045737628557) (((6435 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_95eeab9430fb817d
  have hBridge9 : q11EdgeS002G032082P05AtanSeries.hi = N3.frac (-567448405193655214017700105514499945061145480051871327578514932114608196868693771686996387361246288993376286311445508522721784016424513200827507) (((6435 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6df795b8d7daddc0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) + (-567448405198648300411527723574072169154122030452537383648383493706238417581110146923379715398337401546503375529417984227077262999704045737628557 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) = (60465499485624769032093963286965022063991258318399995463109780374614103839237526464900365259973885038136531678649829839584090046310602230103163539584264971267 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G032082P05AtanSeries.lo) = N3.frac (60465499485624769032093963286965022063991258318399995463109780374614103839237526464900365259973885038136531678649829839584090046310602230103163539584264971267) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) + (-567448405193655214017700105514499945061145480051871327578514932114608196868693771686996387361246288993376286311445508522721784016424513200827507 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) = (60465499486100946858368494887369893922245172873668502355534930202237274703764054003763484135711549806342415055491319115358706201130456497682702199871014689789 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G032082P05AtanSeries.hi) = N3.frac (60465499486100946858368494887369893922245172873668502355534930202237274703764054003763484135711549806342415055491319115358706201130456497682702199871014689789) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G032082P05AtanShifted.lo = N3.frac (60465499485624769032093963286965022063991258318399995463109780374614103839237526464900365259973885038136531678649829839584090046310602230103163539584264971267) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d3f9d542fe9ff114
  have hBridge21 : q11EdgeS002G032082P05AtanShifted.hi = N3.frac (60465499486100946858368494887369893922245172873668502355534930202237274703764054003763484135711549806342415055491319115358706201130456497682702199871014689789) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_00f1ef8833f7cd41
  have hInt22 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (60465499485624769032093963286965022063991258318399995463109780374614103839237526464900365259973885038136531678649829839584090046310602230103163539584264971267 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) = (60465499485624769032093963286965022063991258318399995463109780374614103839237526464900365259973885038136531678649829839584090046310602230103163539584264971267 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G032082P05AtanSeries.lo) = q11EdgeS002G032082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (60465499486100946858368494887369893922245172873668502355534930202237274703764054003763484135711549806342415055491319115358706201130456497682702199871014689789 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) = (60465499486100946858368494887369893922245172873668502355534930202237274703764054003763484135711549806342415055491319115358706201130456497682702199871014689789 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G032082P05AtanSeries.hi) = q11EdgeS002G032082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G032082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9b1dad1bba492580 : q11EdgeS002G032082P05AtanPositive.lo = N3.frac (674228488017264297964861657279694340909988390931000118515702361994640700933652188388674744879999746325864080718886883601919798744637462184147352316429726655491) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G032082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bbbd3192a20ebbd0 : q11EdgeS002G032082P05AtanPositive.hi = N3.frac (674228488017740475793474792475520327938584754838148279997410352900275317657134410643401570665242268912371983801399907149886168312725477879228038557456544029693) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G032082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P05AtanPositive_exact : atanP q11EdgeS002G032082P05AtanMagnitude = q11EdgeS002G032082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G032082P05AtanMagnitude q11EdgeS002G032082P05AtanReduced q11EdgeS002G032082P05AtanShifted q11EdgeS002G032082P05AtanPositive
    q11EdgeS002G032082P05AtanReduced_exact q11EdgeS002G032082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P05AtanMagnitude = N3.frac (3809322459837293803333) (495219387175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (495219387175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495219387174999999999 rfl
  have hInt7 : (1 : Int) * 495219387175000000000 < (3809322459837293803333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3314103072662293803332 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G032082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G032082P05AtanShifted.lo = N3.frac (60465499485624769032093963286965022063991258318399995463109780374614103839237526464900365259973885038136531678649829839584090046310602230103163539584264971267) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d3f9d542fe9ff114
  have hBridge24 : q11EdgeS002G032082P05AtanShifted.hi = N3.frac (60465499486100946858368494887369893922245172873668502355534930202237274703764054003763484135711549806342415055491319115358706201130456497682702199871014689789) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_00f1ef8833f7cd41
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) - (60465499486100946858368494887369893922245172873668502355534930202237274703764054003763484135711549806342415055491319115358706201130456497682702199871014689789 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) = (674228488017264297964861657279694340909988390931000118515702361994640700933652188388674744879999746325864080718886883601919798744637462184147352316429726655491 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082P05AtanShifted.hi) = N3.frac (674228488017264297964861657279694340909988390931000118515702361994640700933652188388674744879999746325864080718886883601919798744637462184147352316429726655491) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) - (60465499485624769032093963286965022063991258318399995463109780374614103839237526464900365259973885038136531678649829839584090046310602230103163539584264971267 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) = (674228488017740475793474792475520327938584754838148279997410352900275317657134410643401570665242268912371983801399907149886168312725477879228038557456544029693 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082P05AtanShifted.lo) = N3.frac (674228488017740475793474792475520327938584754838148279997410352900275317657134410643401570665242268912371983801399907149886168312725477879228038557456544029693) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G032082P05AtanPositive.lo = N3.frac (674228488017264297964861657279694340909988390931000118515702361994640700933652188388674744879999746325864080718886883601919798744637462184147352316429726655491) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9b1dad1bba492580
  have hBridge46 : q11EdgeS002G032082P05AtanPositive.hi = N3.frac (674228488017740475793474792475520327938584754838148279997410352900275317657134410643401570665242268912371983801399907149886168312725477879228038557456544029693) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bbbd3192a20ebbd0
  have hInt47 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (674228488017264297964861657279694340909988390931000118515702361994640700933652188388674744879999746325864080718886883601919798744637462184147352316429726655491 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) = (674228488017264297964861657279694340909988390931000118515702361994640700933652188388674744879999746325864080718886883601919798744637462184147352316429726655491 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082P05AtanShifted.hi) = q11EdgeS002G032082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (674228488017740475793474792475520327938584754838148279997410352900275317657134410643401570665242268912371983801399907149886168312725477879228038557456544029693 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) = (674228488017740475793474792475520327938584754838148279997410352900275317657134410643401570665242268912371983801399907149886168312725477879228038557456544029693 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082P05AtanShifted.lo) = q11EdgeS002G032082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G032082P05AtanValue_exact : atanI q11EdgeS002G032082P05AtanArgument = q11EdgeS002G032082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G032082P05AtanArgument q11EdgeS002G032082P05AtanMagnitude q11EdgeS002G032082P05AtanPositive q11EdgeS002G032082P05AtanValue
    q11EdgeS002G032082P05AtanMagnitude_exact q11EdgeS002G032082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P05AtanArgument = N3.frac (3809322459837293803333) (495219387175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (495219387175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495219387174999999999 rfl
  have hInt7 : (0 : Int) * 495219387175000000000 ≤ (3809322459837293803333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3809322459837293803333 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G032082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082P05AtanPositive.lo = N3.frac (674228488017264297964861657279694340909988390931000118515702361994640700933652188388674744879999746325864080718886883601919798744637462184147352316429726655491) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9b1dad1bba492580
  have hBridge10 : q11EdgeS002G032082P05AtanPositive.hi = N3.frac (674228488017740475793474792475520327938584754838148279997410352900275317657134410643401570665242268912371983801399907149886168312725477879228038557456544029693) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bbbd3192a20ebbd0
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1584967336500 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) ≤ (674228488017264297964861657279694340909988390931000118515702361994640700933652188388674744879999746325864080718886883601919798744637462184147352316429726655491 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27877566271776419276284302551591096088964492256395990730627796909314614785750212684919016372005782468858056256333568517911186495760344078212983693645778518016 rfl
  have hInt13 : (674228488017264297964861657279694340909988390931000118515702361994640700933652188388674744879999746325864080718886883601919798744637462184147352316429726655491 : Int) * 1099511627776 < ((1584967336500 : Int)+1) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 439843152812446614792205567824339821767603723345893181060511146263426767115221350975484924762301071969492626397298716982318329652253187057787016306354221481983 rfl
  have hBridge14 : (rdn q11EdgeS002G032082P05AtanPositive.lo) = N3.frac (1584967336500) 1099511627776 := root129_rdn_cert (1584967336500 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1584967336502 : Int)-1) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) < (674228488017740475793474792475520327938584754838148279997410352900275317657134410643401570665242268912371983801399907149886168312725477879228038557456544029693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 83719906636822812945181950829509718255726629412563948300410697666383107177283778370090483261449221772849935546623101331325871283748217472735628471164907552767 rfl
  have hInt17 : (674228488017740475793474792475520327938584754838148279997410352900275317657134410643401570665242268912371983801399907149886168312725477879228038557456544029693 : Int) * 1099511627776 ≤ (1584967336502 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 384000812447400221123307919546421199600841586189725223490728245506358274723687785290313457872857632665500747107009184168903644864265313663264371528835092447232 rfl
  have hBridge18 : (rup q11EdgeS002G032082P05AtanPositive.hi) = N3.frac (1584967336502) 1099511627776 := root129_rup_cert (1584967336502 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G032082P05AtanValue.lo = N3.frac (396241834125) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G032082P05AtanValue.hi = N3.frac (792483668251) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1584967336500 : Int) * 274877906944 = (396241834125 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G032082P05AtanPositive.lo) = q11EdgeS002G032082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1584967336502 : Int) * 549755813888 = (792483668251 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G032082P05AtanPositive.hi) = q11EdgeS002G032082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G032082P05 : EV := ⟨⟨((-324695806205 : Rat) / 549755813888), ((-649391612407 : Rat) / 1099511627776)⟩, ⟨((232044039225 : Rat) / 549755813888), ((464088078451 : Rat) / 1099511627776)⟩, ⟨((396241834125 : Rat) / 274877906944), ((792483668251 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G032082P05AtU_exact : edge q11EdgeS002G032082P05U q11EdgeS002G032082Y = q11EdgeS002G032082P05 := by
  refine q11Edge082_exact q11EdgeS002G032082P05U q11EdgeS002G032082Y q11EdgeS002G032082P05LogArgument q11EdgeS002G032082P05AtanArgument q11EdgeS002G032082P05LogValue q11EdgeS002G032082P05AtanValue q11EdgeS002G032082P05
    q11EdgeS002G032082P05LogArgument_exact q11EdgeS002G032082P05AtanArgument_exact q11EdgeS002G032082P05LogValue_exact q11EdgeS002G032082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P05U = N3.frac (3809322459837293803333) (2518706145301118022500) := rfl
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
  have hInt18 : (0 : Int) * 2518706145301118022500 ≤ (3809322459837293803333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3809322459837293803333 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G032082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007482458120447209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007482458120447208 rfl
  have hInt22 : (0 : Int) * 1007482458120447209 ≤ (198087754870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198087754870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G032082P05LogValue.lo = N3.frac (232044039225) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G032082P05LogValue.hi = N3.frac (464088078451) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (232044039225 : Int) * (549755813888 : Int) = (232044039225 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P05LogValue.lo) = N3.frac (232044039225) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (464088078451 : Int) * (1099511627776 : Int) = (464088078451 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P05LogValue.hi) = N3.frac (464088078451) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G032082P05AtanValue.lo = N3.frac (396241834125) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G032082P05AtanValue.hi = N3.frac (792483668251) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((232044039225 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-317711774663 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P05LogValue.lo) - (1 : Rat)) = N3.frac (-317711774663) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2518706145301118022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1384673346854723325295832596480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3809322459837293803333 : Int) * (-317711774663 : Int) * (1384673346854723325295832596480000 : Int) = (-1210266598978531156488260334351779 : Int) * 2518706145301118022500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1210266598978531156488260334351779) (1384673346854723325295832596480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2163552104460505195774738432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (198087754870000000 : Int) * (396241834125 : Int) * (2163552104460505195774738432 : Int) = (613208244589001569833984375 : Int) * 1007482458120447209 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G032082Y * q11EdgeS002G032082P05AtanValue.lo) = N3.frac (613208244589001569833984375) (2163552104460505195774738432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1384673346854723325295832596480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2163552104460505195774738432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1384673346854723325295832596480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1210266598978531156488260334351779 : Int) * 2163552104460505195774738432 + (613208244589001569833984375 : Int) * 1384673346854723325295832596480000) * (1384673346854723325295832596480000 : Int) = (-817813322441570151794510334351779 : Int) * 1384673346854723325295832596480000 * 2163552104460505195774738432 := rfl
  have hBridge57 : ((q11EdgeS002G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P05AtanValue.lo)) = N3.frac (-817813322441570151794510334351779) (1384673346854723325295832596480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((464088078451 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-635423549325 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P05LogValue.hi) - (1 : Rat)) = N3.frac (-635423549325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2518706145301118022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110773867748377866023666607718400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3809322459837293803333 : Int) * (-635423549325 : Int) * (110773867748377866023666607718400 : Int) = (-96821327918130119620667334996009 : Int) * 2518706145301118022500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P05LogValue.hi) - (1 : Rat))) = N3.frac (-96821327918130119620667334996009) (110773867748377866023666607718400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4327104208921010391549476864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (198087754870000000 : Int) * (792483668251 : Int) * (4327104208921010391549476864 : Int) = (1226416489179550700252890625 : Int) * 1007482458120447209 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G032082Y * q11EdgeS002G032082P05AtanValue.hi) = N3.frac (1226416489179550700252890625) (4327104208921010391549476864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110773867748377866023666607718400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4327104208921010391549476864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110773867748377866023666607718400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-96821327918130119620667334996009 : Int) * 4327104208921010391549476864 + (1226416489179550700252890625 : Int) * 110773867748377866023666607718400) * (110773867748377866023666607718400 : Int) = (-65425065795133621694193334996009 : Int) * 110773867748377866023666607718400 * 4327104208921010391549476864 := rfl
  have hBridge77 : ((q11EdgeS002G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P05AtanValue.hi)) = N3.frac (-65425065795133621694193334996009) (110773867748377866023666607718400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1384673346854723325295832596480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-649391612410 : Int) * 1384673346854723325295832596480000 ≤ (-817813322441570151794510334351779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 510433989420204897605552225386496 rfl
  have hInt80 : (-817813322441570151794510334351779 : Int) * 1099511627776 < ((-649391612410 : Int)+1) * 1384673346854723325295832596480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 874239357434518427690280371093503 rfl
  have hBridge81 : (rdn ((q11EdgeS002G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P05AtanValue.lo))) = N3.frac (-649391612410) 1099511627776 := root129_rdn_cert (-649391612410 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110773867748377866023666607718400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-649391612407 : Int)-1) * 110773867748377866023666607718400 < (-65425065795133621694193334996009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30382715158357225767471956361215 rfl
  have hInt84 : (-65425065795133621694193334996009 : Int) * 1099511627776 ≤ (-649391612407 : Int) * 110773867748377866023666607718400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80391152590020640256194651357184 rfl
  have hBridge85 : (rup ((q11EdgeS002G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P05AtanValue.hi))) = N3.frac (-649391612407) 1099511627776 := root129_rup_cert (-649391612407 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G032082P05.g.lo = N3.frac (-324695806205) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-649391612410 : Int) * 549755813888 = (-324695806205 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P05AtanValue.lo))) = q11EdgeS002G032082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G032082P05.g.hi = N3.frac (-649391612407) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-649391612407 : Int) * 1099511627776 = (-649391612407 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P05AtanValue.hi))) = q11EdgeS002G032082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G032082P05.l.lo = N3.frac (232044039225) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (232044039225 : Int) * 549755813888 = (232044039225 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P05LogValue.lo) = q11EdgeS002G032082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G032082P05.l.hi = N3.frac (464088078451) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (464088078451 : Int) * 1099511627776 = (464088078451 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P05LogValue.hi) = q11EdgeS002G032082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G032082P05.a.lo = N3.frac (396241834125) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (396241834125 : Int) * 274877906944 = (396241834125 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G032082P05AtanValue.lo = q11EdgeS002G032082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G032082P05.a.hi = N3.frac (792483668251) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (792483668251 : Int) * 549755813888 = (792483668251 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G032082P05AtanValue.hi = q11EdgeS002G032082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G032082P05_exact : edge (q11EdgeS002G032082X - pinnedEdge 5) q11EdgeS002G032082Y = q11EdgeS002G032082P05 := by
  rw [q11EdgeS002G032082P05U_exact]
  exact q11EdgeS002G032082P05AtU_exact

end Li2Lean.P0.Q11Data
end
