/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G023.Coordinates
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
def q11EdgeS002G023082P06U : Rat := ((6995605886145644653209 : Rat) / 5031641552646805205000)
def q11EdgeS002G023082P06LogArgument : Rat := ((49768159045451146060230330741356369873997681 : Rat) / 25317416714321952595474113293215092025000000)
def q11EdgeS002G023082P06AtanArgument : Rat := ((2331868628715214884403 : Rat) / 303618424850000000000)
theorem q11EdgeS002G023082P06U_exact : q11EdgeS002G023082X - pinnedEdge 6 = q11EdgeS002G023082P06U := by
  have hBridge1 : q11EdgeS002G023082X = N3.frac (12027247438792449858209) (5031641552646805205000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027247438792449858209 : Int) * 32 - (32 : Int) * 5031641552646805205000) * (5031641552646805205000 : Int) = (6995605886145644653209 : Int) * 5031641552646805205000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G023082X - pinnedEdge 6) = N3.frac (6995605886145644653209) (5031641552646805205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G023082P06U = N3.frac (6995605886145644653209) (5031641552646805205000) := rfl
  have hInt9 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6995605886145644653209 : Int) * 5031641552646805205000 = (6995605886145644653209 : Int) * 5031641552646805205000 := rfl
  have hBridge12 : (q11EdgeS002G023082X - pinnedEdge 6) = q11EdgeS002G023082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G023082P06LogArgument_exact : q11EdgeS002G023082P06U ^ 2 + q11EdgeS002G023082Y ^ 2 = q11EdgeS002G023082P06LogArgument := by
  have hBridge1 : q11EdgeS002G023082P06U = N3.frac (6995605886145644653209) (5031641552646805205000) := rfl
  have hInt2 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6995605886145644653209 : Int) * (6995605886145644653209 : Int) * (25317416714321952595474113293215092025000000 : Int) = (48938501714275590182527830741356369873997681 : Int) * 5031641552646805205000 * 5031641552646805205000 := rfl
  have hBridge6 : (q11EdgeS002G023082P06U * q11EdgeS002G023082P06U) = N3.frac (48938501714275590182527830741356369873997681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P06U ^ 2) = (q11EdgeS002G023082P06U * q11EdgeS002G023082P06U) := pow_two q11EdgeS002G023082P06U
  have hBridge8 : (q11EdgeS002G023082P06U ^ 2) = N3.frac (48938501714275590182527830741356369873997681) (25317416714321952595474113293215092025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt10 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012696668572878103818964531728603681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182171054910000000 : Int) * (182171054910000000 : Int) * (1012696668572878103818964531728603681 : Int) = (33186293247022235108100000000000000 : Int) * 1006328310529361041 * 1006328310529361041 := rfl
  have hBridge14 : (q11EdgeS002G023082Y * q11EdgeS002G023082Y) = N3.frac (33186293247022235108100000000000000) (1012696668572878103818964531728603681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G023082Y ^ 2) = (q11EdgeS002G023082Y * q11EdgeS002G023082Y) := pow_two q11EdgeS002G023082Y
  have hBridge16 : (q11EdgeS002G023082Y ^ 2) = N3.frac (33186293247022235108100000000000000) (1012696668572878103818964531728603681) := hBridge15.trans hBridge14
  have hInt17 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012696668572878103818964531728603681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((48938501714275590182527830741356369873997681 : Int) * 1012696668572878103818964531728603681 + (33186293247022235108100000000000000 : Int) * 25317416714321952595474113293215092025000000) * (25317416714321952595474113293215092025000000 : Int) = (49768159045451146060230330741356369873997681 : Int) * 25317416714321952595474113293215092025000000 * 1012696668572878103818964531728603681 := rfl
  have hBridge21 : ((q11EdgeS002G023082P06U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = N3.frac (49768159045451146060230330741356369873997681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G023082P06LogArgument = N3.frac (49768159045451146060230330741356369873997681) (25317416714321952595474113293215092025000000) := rfl
  have hInt23 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49768159045451146060230330741356369873997681 : Int) * 25317416714321952595474113293215092025000000 = (49768159045451146060230330741356369873997681 : Int) * 25317416714321952595474113293215092025000000 := rfl
  have hBridge26 : ((q11EdgeS002G023082P06U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = q11EdgeS002G023082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G023082P06AtanArgument_exact : q11EdgeS002G023082P06U / q11EdgeS002G023082Y = q11EdgeS002G023082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G023082P06U = N3.frac (6995605886145644653209) (5031641552646805205000) := rfl
  have hBridge2 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (182171054910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6995605886145644653209 : Int) * 1006328310529361041 * (303618424850000000000 : Int) = (2331868628715214884403 : Int) * 5031641552646805205000 * (182171054910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G023082P06U / q11EdgeS002G023082Y) = N3.frac (2331868628715214884403) (303618424850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G023082P06AtanArgument = N3.frac (2331868628715214884403) (303618424850000000000) := rfl
  have hInt10 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2331868628715214884403 : Int) * 303618424850000000000 = (2331868628715214884403 : Int) * 303618424850000000000 := rfl
  have hBridge13 : (q11EdgeS002G023082P06U / q11EdgeS002G023082Y) = q11EdgeS002G023082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G023082P06LogK : Int := 1
def q11EdgeS002G023082P06LogDown : Rat := ((1080692200569 : Rat) / 1099511627776)
def q11EdgeS002G023082P06LogUp : Rat := ((540346100285 : Rat) / 549755813888)
def q11EdgeS002G023082P06LogY : Rat := ((-18819427207 : Rat) / 2180203828345)
theorem q11EdgeS002G023082P06LogK_exact : logRed q11EdgeS002G023082P06LogArgument = q11EdgeS002G023082P06LogK := by
  have hBridge1 : q11EdgeS002G023082P06LogArgument = N3.frac (49768159045451146060230330741356369873997681) (25317416714321952595474113293215092025000000) := rfl
  have hInt2 : (25317416714321952595474113293215092025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11542991144045980388069720592040840189487279 : Int) * 49768159045451146060230330741356369873997681 + (22690838705993937976520340121043524411061977 : Int) * 25317416714321952595474113293215092025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G023082P06LogArgument.num = (49768159045451146060230330741356369873997681 : Int) ∧ q11EdgeS002G023082P06LogArgument.den = (25317416714321952595474113293215092025000000 : Nat) := N3.canonical hInt2 (-11542991144045980388069720592040840189487279) (22690838705993937976520340121043524411061977) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49768159045451146060230330741356369873997681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49768159045451146060230330741356369873997681 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49768159045451146060230330741356369873997681 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25317416714321952595474113293215092025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25317416714321952595474113293215092025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25317416714321952595474113293215092025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50634833428643905190948226586430184050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49768159045451146060230330741356369873997681 : Int) * 1 * (50634833428643905190948226586430184050000000 : Int) = (49768159045451146060230330741356369873997681 : Int) * 25317416714321952595474113293215092025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G023082P06LogArgument / pow2z (1 : Int)) = N3.frac (49768159045451146060230330741356369873997681) (50634833428643905190948226586430184050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50634833428643905190948226586430184050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50634833428643905190948226586430184049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49768159045451146060230330741356369873997681 : Int) * 3 ≤ (4 : Int) * 50634833428643905190948226586430184050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53234856578222182583101914121651626578006957 rfl
  have hBridge42 : (q11EdgeS002G023082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50634833428643905190948226586430184050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50634833428643905190948226586430184049999999 rfl
  have hInt45 : (2 : Int) * 50634833428643905190948226586430184050000000 ≤ (49768159045451146060230330741356369873997681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48034810279065627798794539051208741521993043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G023082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G023082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G023082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49768159045451146060230330741356369873997681 : Int) - (Nat.log2 25317416714321952595474113293215092025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G023082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G023082P06LogDown_exact : rdn (q11EdgeS002G023082P06LogArgument / pow2z q11EdgeS002G023082P06LogK) = q11EdgeS002G023082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G023082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G023082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P06LogArgument = N3.frac (49768159045451146060230330741356369873997681) (25317416714321952595474113293215092025000000) := rfl
  have hInt10 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50634833428643905190948226586430184050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49768159045451146060230330741356369873997681 : Int) * 1 * (50634833428643905190948226586430184050000000 : Int) = (49768159045451146060230330741356369873997681 : Int) * 25317416714321952595474113293215092025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P06LogArgument / pow2z q11EdgeS002G023082P06LogK) = N3.frac (49768159045451146060230330741356369873997681) (50634833428643905190948226586430184050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50634833428643905190948226586430184050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1080692200569 : Int) * 50634833428643905190948226586430184050000000 ≤ (49768159045451146060230330741356369873997681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32902834672939161478328407187333528309187456 rfl
  have hInt18 : (49768159045451146060230330741356369873997681 : Int) * 1099511627776 < ((1080692200569 : Int)+1) * 50634833428643905190948226586430184050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17731998755704743712619819399096655740812543 rfl
  have hBridge19 : (rdn (q11EdgeS002G023082P06LogArgument / pow2z q11EdgeS002G023082P06LogK)) = N3.frac (1080692200569) 1099511627776 := root129_rdn_cert (1080692200569 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082P06LogDown = N3.frac (1080692200569) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1080692200569 : Int) * 1099511627776 = (1080692200569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G023082P06LogArgument / pow2z q11EdgeS002G023082P06LogK)) = q11EdgeS002G023082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082P06LogUp_exact : rup (q11EdgeS002G023082P06LogArgument / pow2z q11EdgeS002G023082P06LogK) = q11EdgeS002G023082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G023082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G023082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P06LogArgument = N3.frac (49768159045451146060230330741356369873997681) (25317416714321952595474113293215092025000000) := rfl
  have hInt10 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50634833428643905190948226586430184050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49768159045451146060230330741356369873997681 : Int) * 1 * (50634833428643905190948226586430184050000000 : Int) = (49768159045451146060230330741356369873997681 : Int) * 25317416714321952595474113293215092025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P06LogArgument / pow2z q11EdgeS002G023082P06LogK) = N3.frac (49768159045451146060230330741356369873997681) (50634833428643905190948226586430184050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50634833428643905190948226586430184050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1080692200570 : Int)-1) * 50634833428643905190948226586430184050000000 < (49768159045451146060230330741356369873997681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32902834672939161478328407187333528309187455 rfl
  have hInt18 : (49768159045451146060230330741356369873997681 : Int) * 1099511627776 ≤ (1080692200570 : Int) * 50634833428643905190948226586430184050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17731998755704743712619819399096655740812544 rfl
  have hBridge19 : (rup (q11EdgeS002G023082P06LogArgument / pow2z q11EdgeS002G023082P06LogK)) = N3.frac (1080692200570) 1099511627776 := root129_rup_cert (1080692200570 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082P06LogUp = N3.frac (540346100285) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1080692200570 : Int) * 549755813888 = (540346100285 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G023082P06LogArgument / pow2z q11EdgeS002G023082P06LogK)) = q11EdgeS002G023082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082P06LogY_exact : logCoordinate q11EdgeS002G023082P06LogDown = q11EdgeS002G023082P06LogY := by
  have hBridge1 : q11EdgeS002G023082P06LogDown = N3.frac (1080692200569) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1080692200569 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-18819427207 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G023082P06LogDown - (1 : Rat)) = N3.frac (-18819427207) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1080692200569 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2180203828345 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G023082P06LogDown + (1 : Rat)) = N3.frac (2180203828345) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-18819427207 : Int) * 1099511627776 * (2180203828345 : Int) = (-18819427207 : Int) * 1099511627776 * (2180203828345 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G023082P06LogDown - (1 : Rat)) / (q11EdgeS002G023082P06LogDown + (1 : Rat))) = N3.frac (-18819427207) (2180203828345) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G023082P06LogDown = ((q11EdgeS002G023082P06LogDown - (1 : Rat)) / (q11EdgeS002G023082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G023082P06LogDown = N3.frac (-18819427207) (2180203828345) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G023082P06LogY = N3.frac (-18819427207) (2180203828345) := rfl
  have hInt23 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-18819427207 : Int) * 2180203828345 = (-18819427207 : Int) * 2180203828345 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G023082P06LogDown = q11EdgeS002G023082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G023082P06LogH0 : Rat := ((240224313293646615459938128420281763872253347248482515874741865844470057258102473160803196402817456049207517470607544995612516 : Rat) / 240218346748357380117280733271745245680473163628291339113893762096581829481370079790143187906540470920850745261281213857421875)
def q11EdgeS002G023082P06LogH1 : Rat := ((16846517580340462113859572528142697535530774472573926239727179597447852848771765806296616572223147009 : Rat) / 50537293279502891995467385524190690637573113945056014274700271061099471803605669983642502175101171875)
def q11EdgeS002G023082P06LogH2 : Rat := ((2126526957014346867588857254976243886695535368964428524663161613150327997216 : Rat) / 10632068893114021150945734829193326754012868454073552057481275940181540921875)
def q11EdgeS002G023082P06LogH3 : Rat := ((2236911259844698374372794938856127451609829259083663 : Rat) / 15657471369888195617693784323935384141466617114783125)
def q11EdgeS002G023082P06LogH4 : Rat := ((52289363601995732626216916 : Rat) / 470575584579889228318463475)
def q11EdgeS002G023082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082P06LogP1 : Rat := ((354170840399571820849 : Rat) / 4753288733130194225439025)
def q11EdgeS002G023082P06LogP2 : Rat := ((125436984189338975020497326336585351080801 : Rat) / 22593753780502446778778909558348317664453992950625)
def q11EdgeS002G023082P06LogP3 : Rat := ((44426122107525988002089953709006000305827769419295585695420049 : Rat) / 107394635283980011625714493224175017717301701556298505631123999395773140625)
def q11EdgeS002G023082P06LogP4 : Rat := ((15734437002516475996294293053262581114352926622624482487094959438438066898830801601 : Rat) / 510477709893968606014822076001926168056294080253091053279800717788883553571774444279217193687890625)
def q11EdgeS002G023082P06LogP5 : Rat := ((5572678776395380060576776566842285145597853354372834346033863290612383528721596932181012904877834379249 : Rat) / 2426447946953104849669502356280255006873466299275670092059532950470523530114849290809527150571115867887381265265466806640625)
def q11EdgeS002G023082P06LogP6 : Rat := ((1973680325512809333864607172726898811512120858549643755028099906147148885213421046451196747954042390746700015976374551162401 : Rat) / 11533607687779084472323376230981437136576219872390448281902088209744657152821208979925854411084697289949323276145911761000386822715097590176025390625)
theorem q11EdgeS002G023082P06LogH6_exact : hsum (q11EdgeS002G023082P06LogY ^ 2) 6 0 = q11EdgeS002G023082P06LogH6 := by
  have hBridge1 : q11EdgeS002G023082P06LogY = N3.frac (-18819427207) (2180203828345) := rfl
  have hInt2 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18819427207 : Int) * (-18819427207 : Int) * (4753288733130194225439025 : Int) = (354170840399571820849 : Int) * 2180203828345 * 2180203828345 := rfl
  have hBridge6 : (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) = N3.frac (354170840399571820849) (4753288733130194225439025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P06LogY ^ 2) = (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) := pow_two q11EdgeS002G023082P06LogY
  have hBridge8 : (q11EdgeS002G023082P06LogY ^ 2) = N3.frac (354170840399571820849) (4753288733130194225439025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G023082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G023082P06LogH5_exact : hsum (q11EdgeS002G023082P06LogY ^ 2) 5 1 = q11EdgeS002G023082P06LogH5 := by
  have hBridge1 : q11EdgeS002G023082P06LogY = N3.frac (-18819427207) (2180203828345) := rfl
  have hInt2 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18819427207 : Int) * (-18819427207 : Int) * (4753288733130194225439025 : Int) = (354170840399571820849 : Int) * 2180203828345 * 2180203828345 := rfl
  have hBridge6 : (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) = N3.frac (354170840399571820849) (4753288733130194225439025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P06LogY ^ 2) = (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) := pow_two q11EdgeS002G023082P06LogY
  have hBridge8 : (q11EdgeS002G023082P06LogY ^ 2) = N3.frac (354170840399571820849) (4753288733130194225439025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (354170840399571820849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4753288733130194225439025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G023082P06LogY ^ 2) * q11EdgeS002G023082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082P06LogY ^ 2) * q11EdgeS002G023082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082P06LogY ^ 2) * q11EdgeS002G023082P06LogH6)) = q11EdgeS002G023082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P06LogY ^ 2) 5 0 q11EdgeS002G023082P06LogH6 q11EdgeS002G023082P06LogH5 q11EdgeS002G023082P06LogH6_exact hBridge32
theorem q11EdgeS002G023082P06LogH4_exact : hsum (q11EdgeS002G023082P06LogY ^ 2) 4 2 = q11EdgeS002G023082P06LogH4 := by
  have hBridge1 : q11EdgeS002G023082P06LogY = N3.frac (-18819427207) (2180203828345) := rfl
  have hInt2 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18819427207 : Int) * (-18819427207 : Int) * (4753288733130194225439025 : Int) = (354170840399571820849 : Int) * 2180203828345 * 2180203828345 := rfl
  have hBridge6 : (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) = N3.frac (354170840399571820849) (4753288733130194225439025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P06LogY ^ 2) = (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) := pow_two q11EdgeS002G023082P06LogY
  have hBridge8 : (q11EdgeS002G023082P06LogY ^ 2) = N3.frac (354170840399571820849) (4753288733130194225439025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P06LogH4 = N3.frac (52289363601995732626216916) (470575584579889228318463475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52286176064432136479829275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (354170840399571820849 : Int) * (1 : Int) * (52286176064432136479829275 : Int) = (354170840399571820849 : Int) * 4753288733130194225439025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G023082P06LogY ^ 2) * q11EdgeS002G023082P06LogH5) = N3.frac (354170840399571820849) (52286176064432136479829275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52286176064432136479829275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (470575584579889228318463475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52286176064432136479829275 + (354170840399571820849 : Int) * 9) * (470575584579889228318463475 : Int) = (52289363601995732626216916 : Int) * 9 * 52286176064432136479829275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082P06LogY ^ 2) * q11EdgeS002G023082P06LogH5)) = N3.frac (52289363601995732626216916) (470575584579889228318463475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (470575584579889228318463475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (470575584579889228318463475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52289363601995732626216916 : Int) * 470575584579889228318463475 = (52289363601995732626216916 : Int) * 470575584579889228318463475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082P06LogY ^ 2) * q11EdgeS002G023082P06LogH5)) = q11EdgeS002G023082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P06LogY ^ 2) 4 1 q11EdgeS002G023082P06LogH5 q11EdgeS002G023082P06LogH4 q11EdgeS002G023082P06LogH5_exact hBridge32
theorem q11EdgeS002G023082P06LogH3_exact : hsum (q11EdgeS002G023082P06LogY ^ 2) 3 3 = q11EdgeS002G023082P06LogH3 := by
  have hBridge1 : q11EdgeS002G023082P06LogY = N3.frac (-18819427207) (2180203828345) := rfl
  have hInt2 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18819427207 : Int) * (-18819427207 : Int) * (4753288733130194225439025 : Int) = (354170840399571820849 : Int) * 2180203828345 * 2180203828345 := rfl
  have hBridge6 : (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) = N3.frac (354170840399571820849) (4753288733130194225439025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P06LogY ^ 2) = (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) := pow_two q11EdgeS002G023082P06LogY
  have hBridge8 : (q11EdgeS002G023082P06LogY ^ 2) = N3.frac (354170840399571820849) (4753288733130194225439025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P06LogH3 = N3.frac (2236911259844698374372794938856127451609829259083663) (15657471369888195617693784323935384141466617114783125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P06LogH4 = N3.frac (52289363601995732626216916) (470575584579889228318463475) := rfl
  have hInt19 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (470575584579889228318463475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2236781624269742231099112046276483448780945302111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (354170840399571820849 : Int) * (52289363601995732626216916 : Int) * (2236781624269742231099112046276483448780945302111875 : Int) = (18519367850877610526127511377714689840565281684 : Int) * 4753288733130194225439025 * 470575584579889228318463475 := rfl
  have hBridge23 : ((q11EdgeS002G023082P06LogY ^ 2) * q11EdgeS002G023082P06LogH4) = N3.frac (18519367850877610526127511377714689840565281684) (2236781624269742231099112046276483448780945302111875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2236781624269742231099112046276483448780945302111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15657471369888195617693784323935384141466617114783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2236781624269742231099112046276483448780945302111875 + (18519367850877610526127511377714689840565281684 : Int) * 7) * (15657471369888195617693784323935384141466617114783125 : Int) = (2236911259844698374372794938856127451609829259083663 : Int) * 7 * 2236781624269742231099112046276483448780945302111875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082P06LogY ^ 2) * q11EdgeS002G023082P06LogH4)) = N3.frac (2236911259844698374372794938856127451609829259083663) (15657471369888195617693784323935384141466617114783125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15657471369888195617693784323935384141466617114783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15657471369888195617693784323935384141466617114783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2236911259844698374372794938856127451609829259083663 : Int) * 15657471369888195617693784323935384141466617114783125 = (2236911259844698374372794938856127451609829259083663 : Int) * 15657471369888195617693784323935384141466617114783125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082P06LogY ^ 2) * q11EdgeS002G023082P06LogH4)) = q11EdgeS002G023082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P06LogY ^ 2) 3 2 q11EdgeS002G023082P06LogH4 q11EdgeS002G023082P06LogH3 q11EdgeS002G023082P06LogH4_exact hBridge32
theorem q11EdgeS002G023082P06LogH2_exact : hsum (q11EdgeS002G023082P06LogY ^ 2) 2 4 = q11EdgeS002G023082P06LogH2 := by
  have hBridge1 : q11EdgeS002G023082P06LogY = N3.frac (-18819427207) (2180203828345) := rfl
  have hInt2 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18819427207 : Int) * (-18819427207 : Int) * (4753288733130194225439025 : Int) = (354170840399571820849 : Int) * 2180203828345 * 2180203828345 := rfl
  have hBridge6 : (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) = N3.frac (354170840399571820849) (4753288733130194225439025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P06LogY ^ 2) = (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) := pow_two q11EdgeS002G023082P06LogY
  have hBridge8 : (q11EdgeS002G023082P06LogY ^ 2) = N3.frac (354170840399571820849) (4753288733130194225439025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P06LogH2 = N3.frac (2126526957014346867588857254976243886695535368964428524663161613150327997216) (10632068893114021150945734829193326754012868454073552057481275940181540921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P06LogH3 = N3.frac (2236911259844698374372794938856127451609829259083663) (15657471369888195617693784323935384141466617114783125) := rfl
  have hInt19 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15657471369888195617693784323935384141466617114783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10632068893114021150945734829193326754012868454073552057481275940181540921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (354170840399571820849 : Int) * (2236911259844698374372794938856127451609829259083663 : Int) * (10632068893114021150945734829193326754012868454073552057481275940181540921875 : Int) = (113178391542637399710289137578535892961678149718113166906425114019812841 : Int) * 4753288733130194225439025 * 15657471369888195617693784323935384141466617114783125 := rfl
  have hBridge23 : ((q11EdgeS002G023082P06LogY ^ 2) * q11EdgeS002G023082P06LogH3) = N3.frac (113178391542637399710289137578535892961678149718113166906425114019812841) (10632068893114021150945734829193326754012868454073552057481275940181540921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10632068893114021150945734829193326754012868454073552057481275940181540921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10632068893114021150945734829193326754012868454073552057481275940181540921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10632068893114021150945734829193326754012868454073552057481275940181540921875 + (113178391542637399710289137578535892961678149718113166906425114019812841 : Int) * 5) * (10632068893114021150945734829193326754012868454073552057481275940181540921875 : Int) = (2126526957014346867588857254976243886695535368964428524663161613150327997216 : Int) * 5 * 10632068893114021150945734829193326754012868454073552057481275940181540921875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082P06LogY ^ 2) * q11EdgeS002G023082P06LogH3)) = N3.frac (2126526957014346867588857254976243886695535368964428524663161613150327997216) (10632068893114021150945734829193326754012868454073552057481275940181540921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10632068893114021150945734829193326754012868454073552057481275940181540921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10632068893114021150945734829193326754012868454073552057481275940181540921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2126526957014346867588857254976243886695535368964428524663161613150327997216 : Int) * 10632068893114021150945734829193326754012868454073552057481275940181540921875 = (2126526957014346867588857254976243886695535368964428524663161613150327997216 : Int) * 10632068893114021150945734829193326754012868454073552057481275940181540921875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082P06LogY ^ 2) * q11EdgeS002G023082P06LogH3)) = q11EdgeS002G023082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P06LogY ^ 2) 2 3 q11EdgeS002G023082P06LogH3 q11EdgeS002G023082P06LogH2 q11EdgeS002G023082P06LogH3_exact hBridge32
theorem q11EdgeS002G023082P06LogH1_exact : hsum (q11EdgeS002G023082P06LogY ^ 2) 1 5 = q11EdgeS002G023082P06LogH1 := by
  have hBridge1 : q11EdgeS002G023082P06LogY = N3.frac (-18819427207) (2180203828345) := rfl
  have hInt2 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18819427207 : Int) * (-18819427207 : Int) * (4753288733130194225439025 : Int) = (354170840399571820849 : Int) * 2180203828345 * 2180203828345 := rfl
  have hBridge6 : (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) = N3.frac (354170840399571820849) (4753288733130194225439025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P06LogY ^ 2) = (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) := pow_two q11EdgeS002G023082P06LogY
  have hBridge8 : (q11EdgeS002G023082P06LogY ^ 2) = N3.frac (354170840399571820849) (4753288733130194225439025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P06LogH1 = N3.frac (16846517580340462113859572528142697535530774472573926239727179597447852848771765806296616572223147009) (50537293279502891995467385524190690637573113945056014274700271061099471803605669983642502175101171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P06LogH2 = N3.frac (2126526957014346867588857254976243886695535368964428524663161613150327997216) (10632068893114021150945734829193326754012868454073552057481275940181540921875) := rfl
  have hInt19 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10632068893114021150945734829193326754012868454073552057481275940181540921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50537293279502891995467385524190690637573113945056014274700271061099471803605669983642502175101171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (354170840399571820849 : Int) * (2126526957014346867588857254976243886695535368964428524663161613150327997216 : Int) * (50537293279502891995467385524190690637573113945056014274700271061099471803605669983642502175101171875 : Int) = (753153839498115370444020079133989673069824221921481493755910414695580903209145082449180522756384 : Int) * 4753288733130194225439025 * 10632068893114021150945734829193326754012868454073552057481275940181540921875 := rfl
  have hBridge23 : ((q11EdgeS002G023082P06LogY ^ 2) * q11EdgeS002G023082P06LogH2) = N3.frac (753153839498115370444020079133989673069824221921481493755910414695580903209145082449180522756384) (50537293279502891995467385524190690637573113945056014274700271061099471803605669983642502175101171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50537293279502891995467385524190690637573113945056014274700271061099471803605669983642502175101171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50537293279502891995467385524190690637573113945056014274700271061099471803605669983642502175101171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50537293279502891995467385524190690637573113945056014274700271061099471803605669983642502175101171875 + (753153839498115370444020079133989673069824221921481493755910414695580903209145082449180522756384 : Int) * 3) * (50537293279502891995467385524190690637573113945056014274700271061099471803605669983642502175101171875 : Int) = (16846517580340462113859572528142697535530774472573926239727179597447852848771765806296616572223147009 : Int) * 3 * 50537293279502891995467385524190690637573113945056014274700271061099471803605669983642502175101171875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082P06LogY ^ 2) * q11EdgeS002G023082P06LogH2)) = N3.frac (16846517580340462113859572528142697535530774472573926239727179597447852848771765806296616572223147009) (50537293279502891995467385524190690637573113945056014274700271061099471803605669983642502175101171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50537293279502891995467385524190690637573113945056014274700271061099471803605669983642502175101171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50537293279502891995467385524190690637573113945056014274700271061099471803605669983642502175101171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16846517580340462113859572528142697535530774472573926239727179597447852848771765806296616572223147009 : Int) * 50537293279502891995467385524190690637573113945056014274700271061099471803605669983642502175101171875 = (16846517580340462113859572528142697535530774472573926239727179597447852848771765806296616572223147009 : Int) * 50537293279502891995467385524190690637573113945056014274700271061099471803605669983642502175101171875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082P06LogY ^ 2) * q11EdgeS002G023082P06LogH2)) = q11EdgeS002G023082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P06LogY ^ 2) 1 4 q11EdgeS002G023082P06LogH2 q11EdgeS002G023082P06LogH1 q11EdgeS002G023082P06LogH2_exact hBridge32
theorem q11EdgeS002G023082P06LogH0_exact : hsum (q11EdgeS002G023082P06LogY ^ 2) 0 6 = q11EdgeS002G023082P06LogH0 := by
  have hBridge1 : q11EdgeS002G023082P06LogY = N3.frac (-18819427207) (2180203828345) := rfl
  have hInt2 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18819427207 : Int) * (-18819427207 : Int) * (4753288733130194225439025 : Int) = (354170840399571820849 : Int) * 2180203828345 * 2180203828345 := rfl
  have hBridge6 : (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) = N3.frac (354170840399571820849) (4753288733130194225439025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P06LogY ^ 2) = (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) := pow_two q11EdgeS002G023082P06LogY
  have hBridge8 : (q11EdgeS002G023082P06LogY ^ 2) = N3.frac (354170840399571820849) (4753288733130194225439025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P06LogH0 = N3.frac (240224313293646615459938128420281763872253347248482515874741865844470057258102473160803196402817456049207517470607544995612516) (240218346748357380117280733271745245680473163628291339113893762096581829481370079790143187906540470920850745261281213857421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P06LogH1 = N3.frac (16846517580340462113859572528142697535530774472573926239727179597447852848771765806296616572223147009) (50537293279502891995467385524190690637573113945056014274700271061099471803605669983642502175101171875) := rfl
  have hInt19 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50537293279502891995467385524190690637573113945056014274700271061099471803605669983642502175101171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (240218346748357380117280733271745245680473163628291339113893762096581829481370079790143187906540470920850745261281213857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (354170840399571820849 : Int) * (16846517580340462113859572528142697535530774472573926239727179597447852848771765806296616572223147009 : Int) * (240218346748357380117280733271745245680473163628291339113893762096581829481370079790143187906540470920850745261281213857421875 : Int) = (5966545289235342657395148536518191780183620191176760848103747888227776732393370660008496276985128356772209326331138190641 : Int) * 4753288733130194225439025 * 50537293279502891995467385524190690637573113945056014274700271061099471803605669983642502175101171875 := rfl
  have hBridge23 : ((q11EdgeS002G023082P06LogY ^ 2) * q11EdgeS002G023082P06LogH1) = N3.frac (5966545289235342657395148536518191780183620191176760848103747888227776732393370660008496276985128356772209326331138190641) (240218346748357380117280733271745245680473163628291339113893762096581829481370079790143187906540470920850745261281213857421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (240218346748357380117280733271745245680473163628291339113893762096581829481370079790143187906540470920850745261281213857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (240218346748357380117280733271745245680473163628291339113893762096581829481370079790143187906540470920850745261281213857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 240218346748357380117280733271745245680473163628291339113893762096581829481370079790143187906540470920850745261281213857421875 + (5966545289235342657395148536518191780183620191176760848103747888227776732393370660008496276985128356772209326331138190641 : Int) * 1) * (240218346748357380117280733271745245680473163628291339113893762096581829481370079790143187906540470920850745261281213857421875 : Int) = (240224313293646615459938128420281763872253347248482515874741865844470057258102473160803196402817456049207517470607544995612516 : Int) * 1 * 240218346748357380117280733271745245680473163628291339113893762096581829481370079790143187906540470920850745261281213857421875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082P06LogY ^ 2) * q11EdgeS002G023082P06LogH1)) = N3.frac (240224313293646615459938128420281763872253347248482515874741865844470057258102473160803196402817456049207517470607544995612516) (240218346748357380117280733271745245680473163628291339113893762096581829481370079790143187906540470920850745261281213857421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (240218346748357380117280733271745245680473163628291339113893762096581829481370079790143187906540470920850745261281213857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (240218346748357380117280733271745245680473163628291339113893762096581829481370079790143187906540470920850745261281213857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (240224313293646615459938128420281763872253347248482515874741865844470057258102473160803196402817456049207517470607544995612516 : Int) * 240218346748357380117280733271745245680473163628291339113893762096581829481370079790143187906540470920850745261281213857421875 = (240224313293646615459938128420281763872253347248482515874741865844470057258102473160803196402817456049207517470607544995612516 : Int) * 240218346748357380117280733271745245680473163628291339113893762096581829481370079790143187906540470920850745261281213857421875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082P06LogY ^ 2) * q11EdgeS002G023082P06LogH1)) = q11EdgeS002G023082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P06LogY ^ 2) 0 5 q11EdgeS002G023082P06LogH1 q11EdgeS002G023082P06LogH0 q11EdgeS002G023082P06LogH1_exact hBridge32
theorem q11EdgeS002G023082P06LogP0_exact : (q11EdgeS002G023082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G023082P06LogP0 := by
  have hBridge1 : q11EdgeS002G023082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G023082P06LogP1_exact : (q11EdgeS002G023082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G023082P06LogP1 := by
  have hBridge1 : q11EdgeS002G023082P06LogP1 = N3.frac (354170840399571820849) (4753288733130194225439025) := rfl
  have hBridge2 : q11EdgeS002G023082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082P06LogY = N3.frac (-18819427207) (2180203828345) := rfl
  have hInt4 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18819427207 : Int) * (-18819427207 : Int) * (4753288733130194225439025 : Int) = (354170840399571820849 : Int) * 2180203828345 * 2180203828345 := rfl
  have hBridge8 : (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) = N3.frac (354170840399571820849) (4753288733130194225439025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P06LogY ^ 2) = (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) := pow_two q11EdgeS002G023082P06LogY
  have hBridge10 : (q11EdgeS002G023082P06LogY ^ 2) = N3.frac (354170840399571820849) (4753288733130194225439025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (354170840399571820849 : Int) * (4753288733130194225439025 : Int) = (354170840399571820849 : Int) * 1 * 4753288733130194225439025 := rfl
  have hBridge15 : (q11EdgeS002G023082P06LogP0 * (q11EdgeS002G023082P06LogY ^ 2)) = N3.frac (354170840399571820849) (4753288733130194225439025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (354170840399571820849 : Int) * 4753288733130194225439025 = (354170840399571820849 : Int) * 4753288733130194225439025 := rfl
  have hBridge19 : (q11EdgeS002G023082P06LogP0 * (q11EdgeS002G023082P06LogY ^ 2)) = q11EdgeS002G023082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P06LogY ^ 2) 0 q11EdgeS002G023082P06LogP0 q11EdgeS002G023082P06LogP1 q11EdgeS002G023082P06LogP0_exact hBridge19
theorem q11EdgeS002G023082P06LogP2_exact : (q11EdgeS002G023082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G023082P06LogP2 := by
  have hBridge1 : q11EdgeS002G023082P06LogP2 = N3.frac (125436984189338975020497326336585351080801) (22593753780502446778778909558348317664453992950625) := rfl
  have hBridge2 : q11EdgeS002G023082P06LogP1 = N3.frac (354170840399571820849) (4753288733130194225439025) := rfl
  have hBridge3 : q11EdgeS002G023082P06LogY = N3.frac (-18819427207) (2180203828345) := rfl
  have hInt4 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18819427207 : Int) * (-18819427207 : Int) * (4753288733130194225439025 : Int) = (354170840399571820849 : Int) * 2180203828345 * 2180203828345 := rfl
  have hBridge8 : (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) = N3.frac (354170840399571820849) (4753288733130194225439025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P06LogY ^ 2) = (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) := pow_two q11EdgeS002G023082P06LogY
  have hBridge10 : (q11EdgeS002G023082P06LogY ^ 2) = N3.frac (354170840399571820849) (4753288733130194225439025) := hBridge9.trans hBridge8
  have hInt11 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22593753780502446778778909558348317664453992950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (354170840399571820849 : Int) * (354170840399571820849 : Int) * (22593753780502446778778909558348317664453992950625 : Int) = (125436984189338975020497326336585351080801 : Int) * 4753288733130194225439025 * 4753288733130194225439025 := rfl
  have hBridge15 : (q11EdgeS002G023082P06LogP1 * (q11EdgeS002G023082P06LogY ^ 2)) = N3.frac (125436984189338975020497326336585351080801) (22593753780502446778778909558348317664453992950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22593753780502446778778909558348317664453992950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22593753780502446778778909558348317664453992950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125436984189338975020497326336585351080801 : Int) * 22593753780502446778778909558348317664453992950625 = (125436984189338975020497326336585351080801 : Int) * 22593753780502446778778909558348317664453992950625 := rfl
  have hBridge19 : (q11EdgeS002G023082P06LogP1 * (q11EdgeS002G023082P06LogY ^ 2)) = q11EdgeS002G023082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P06LogY ^ 2) 1 q11EdgeS002G023082P06LogP1 q11EdgeS002G023082P06LogP2 q11EdgeS002G023082P06LogP1_exact hBridge19
theorem q11EdgeS002G023082P06LogP3_exact : (q11EdgeS002G023082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G023082P06LogP3 := by
  have hBridge1 : q11EdgeS002G023082P06LogP3 = N3.frac (44426122107525988002089953709006000305827769419295585695420049) (107394635283980011625714493224175017717301701556298505631123999395773140625) := rfl
  have hBridge2 : q11EdgeS002G023082P06LogP2 = N3.frac (125436984189338975020497326336585351080801) (22593753780502446778778909558348317664453992950625) := rfl
  have hBridge3 : q11EdgeS002G023082P06LogY = N3.frac (-18819427207) (2180203828345) := rfl
  have hInt4 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18819427207 : Int) * (-18819427207 : Int) * (4753288733130194225439025 : Int) = (354170840399571820849 : Int) * 2180203828345 * 2180203828345 := rfl
  have hBridge8 : (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) = N3.frac (354170840399571820849) (4753288733130194225439025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P06LogY ^ 2) = (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) := pow_two q11EdgeS002G023082P06LogY
  have hBridge10 : (q11EdgeS002G023082P06LogY ^ 2) = N3.frac (354170840399571820849) (4753288733130194225439025) := hBridge9.trans hBridge8
  have hInt11 : (22593753780502446778778909558348317664453992950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (107394635283980011625714493224175017717301701556298505631123999395773140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125436984189338975020497326336585351080801 : Int) * (354170840399571820849 : Int) * (107394635283980011625714493224175017717301701556298505631123999395773140625 : Int) = (44426122107525988002089953709006000305827769419295585695420049 : Int) * 22593753780502446778778909558348317664453992950625 * 4753288733130194225439025 := rfl
  have hBridge15 : (q11EdgeS002G023082P06LogP2 * (q11EdgeS002G023082P06LogY ^ 2)) = N3.frac (44426122107525988002089953709006000305827769419295585695420049) (107394635283980011625714493224175017717301701556298505631123999395773140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (107394635283980011625714493224175017717301701556298505631123999395773140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (107394635283980011625714493224175017717301701556298505631123999395773140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44426122107525988002089953709006000305827769419295585695420049 : Int) * 107394635283980011625714493224175017717301701556298505631123999395773140625 = (44426122107525988002089953709006000305827769419295585695420049 : Int) * 107394635283980011625714493224175017717301701556298505631123999395773140625 := rfl
  have hBridge19 : (q11EdgeS002G023082P06LogP2 * (q11EdgeS002G023082P06LogY ^ 2)) = q11EdgeS002G023082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P06LogY ^ 2) 2 q11EdgeS002G023082P06LogP2 q11EdgeS002G023082P06LogP3 q11EdgeS002G023082P06LogP2_exact hBridge19
theorem q11EdgeS002G023082P06LogP4_exact : (q11EdgeS002G023082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G023082P06LogP4 := by
  have hBridge1 : q11EdgeS002G023082P06LogP4 = N3.frac (15734437002516475996294293053262581114352926622624482487094959438438066898830801601) (510477709893968606014822076001926168056294080253091053279800717788883553571774444279217193687890625) := rfl
  have hBridge2 : q11EdgeS002G023082P06LogP3 = N3.frac (44426122107525988002089953709006000305827769419295585695420049) (107394635283980011625714493224175017717301701556298505631123999395773140625) := rfl
  have hBridge3 : q11EdgeS002G023082P06LogY = N3.frac (-18819427207) (2180203828345) := rfl
  have hInt4 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18819427207 : Int) * (-18819427207 : Int) * (4753288733130194225439025 : Int) = (354170840399571820849 : Int) * 2180203828345 * 2180203828345 := rfl
  have hBridge8 : (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) = N3.frac (354170840399571820849) (4753288733130194225439025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P06LogY ^ 2) = (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) := pow_two q11EdgeS002G023082P06LogY
  have hBridge10 : (q11EdgeS002G023082P06LogY ^ 2) = N3.frac (354170840399571820849) (4753288733130194225439025) := hBridge9.trans hBridge8
  have hInt11 : (107394635283980011625714493224175017717301701556298505631123999395773140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (510477709893968606014822076001926168056294080253091053279800717788883553571774444279217193687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44426122107525988002089953709006000305827769419295585695420049 : Int) * (354170840399571820849 : Int) * (510477709893968606014822076001926168056294080253091053279800717788883553571774444279217193687890625 : Int) = (15734437002516475996294293053262581114352926622624482487094959438438066898830801601 : Int) * 107394635283980011625714493224175017717301701556298505631123999395773140625 * 4753288733130194225439025 := rfl
  have hBridge15 : (q11EdgeS002G023082P06LogP3 * (q11EdgeS002G023082P06LogY ^ 2)) = N3.frac (15734437002516475996294293053262581114352926622624482487094959438438066898830801601) (510477709893968606014822076001926168056294080253091053279800717788883553571774444279217193687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (510477709893968606014822076001926168056294080253091053279800717788883553571774444279217193687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (510477709893968606014822076001926168056294080253091053279800717788883553571774444279217193687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15734437002516475996294293053262581114352926622624482487094959438438066898830801601 : Int) * 510477709893968606014822076001926168056294080253091053279800717788883553571774444279217193687890625 = (15734437002516475996294293053262581114352926622624482487094959438438066898830801601 : Int) * 510477709893968606014822076001926168056294080253091053279800717788883553571774444279217193687890625 := rfl
  have hBridge19 : (q11EdgeS002G023082P06LogP3 * (q11EdgeS002G023082P06LogY ^ 2)) = q11EdgeS002G023082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P06LogY ^ 2) 3 q11EdgeS002G023082P06LogP3 q11EdgeS002G023082P06LogP4 q11EdgeS002G023082P06LogP3_exact hBridge19
theorem q11EdgeS002G023082P06LogP5_exact : (q11EdgeS002G023082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G023082P06LogP5 := by
  have hBridge1 : q11EdgeS002G023082P06LogP5 = N3.frac (5572678776395380060576776566842285145597853354372834346033863290612383528721596932181012904877834379249) (2426447946953104849669502356280255006873466299275670092059532950470523530114849290809527150571115867887381265265466806640625) := rfl
  have hBridge2 : q11EdgeS002G023082P06LogP4 = N3.frac (15734437002516475996294293053262581114352926622624482487094959438438066898830801601) (510477709893968606014822076001926168056294080253091053279800717788883553571774444279217193687890625) := rfl
  have hBridge3 : q11EdgeS002G023082P06LogY = N3.frac (-18819427207) (2180203828345) := rfl
  have hInt4 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18819427207 : Int) * (-18819427207 : Int) * (4753288733130194225439025 : Int) = (354170840399571820849 : Int) * 2180203828345 * 2180203828345 := rfl
  have hBridge8 : (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) = N3.frac (354170840399571820849) (4753288733130194225439025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P06LogY ^ 2) = (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) := pow_two q11EdgeS002G023082P06LogY
  have hBridge10 : (q11EdgeS002G023082P06LogY ^ 2) = N3.frac (354170840399571820849) (4753288733130194225439025) := hBridge9.trans hBridge8
  have hInt11 : (510477709893968606014822076001926168056294080253091053279800717788883553571774444279217193687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2426447946953104849669502356280255006873466299275670092059532950470523530114849290809527150571115867887381265265466806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15734437002516475996294293053262581114352926622624482487094959438438066898830801601 : Int) * (354170840399571820849 : Int) * (2426447946953104849669502356280255006873466299275670092059532950470523530114849290809527150571115867887381265265466806640625 : Int) = (5572678776395380060576776566842285145597853354372834346033863290612383528721596932181012904877834379249 : Int) * 510477709893968606014822076001926168056294080253091053279800717788883553571774444279217193687890625 * 4753288733130194225439025 := rfl
  have hBridge15 : (q11EdgeS002G023082P06LogP4 * (q11EdgeS002G023082P06LogY ^ 2)) = N3.frac (5572678776395380060576776566842285145597853354372834346033863290612383528721596932181012904877834379249) (2426447946953104849669502356280255006873466299275670092059532950470523530114849290809527150571115867887381265265466806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2426447946953104849669502356280255006873466299275670092059532950470523530114849290809527150571115867887381265265466806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2426447946953104849669502356280255006873466299275670092059532950470523530114849290809527150571115867887381265265466806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5572678776395380060576776566842285145597853354372834346033863290612383528721596932181012904877834379249 : Int) * 2426447946953104849669502356280255006873466299275670092059532950470523530114849290809527150571115867887381265265466806640625 = (5572678776395380060576776566842285145597853354372834346033863290612383528721596932181012904877834379249 : Int) * 2426447946953104849669502356280255006873466299275670092059532950470523530114849290809527150571115867887381265265466806640625 := rfl
  have hBridge19 : (q11EdgeS002G023082P06LogP4 * (q11EdgeS002G023082P06LogY ^ 2)) = q11EdgeS002G023082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P06LogY ^ 2) 4 q11EdgeS002G023082P06LogP4 q11EdgeS002G023082P06LogP5 q11EdgeS002G023082P06LogP4_exact hBridge19
theorem q11EdgeS002G023082P06LogP6_exact : (q11EdgeS002G023082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G023082P06LogP6 := by
  have hBridge1 : q11EdgeS002G023082P06LogP6 = N3.frac (1973680325512809333864607172726898811512120858549643755028099906147148885213421046451196747954042390746700015976374551162401) (11533607687779084472323376230981437136576219872390448281902088209744657152821208979925854411084697289949323276145911761000386822715097590176025390625) := rfl
  have hBridge2 : q11EdgeS002G023082P06LogP5 = N3.frac (5572678776395380060576776566842285145597853354372834346033863290612383528721596932181012904877834379249) (2426447946953104849669502356280255006873466299275670092059532950470523530114849290809527150571115867887381265265466806640625) := rfl
  have hBridge3 : q11EdgeS002G023082P06LogY = N3.frac (-18819427207) (2180203828345) := rfl
  have hInt4 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18819427207 : Int) * (-18819427207 : Int) * (4753288733130194225439025 : Int) = (354170840399571820849 : Int) * 2180203828345 * 2180203828345 := rfl
  have hBridge8 : (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) = N3.frac (354170840399571820849) (4753288733130194225439025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P06LogY ^ 2) = (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) := pow_two q11EdgeS002G023082P06LogY
  have hBridge10 : (q11EdgeS002G023082P06LogY ^ 2) = N3.frac (354170840399571820849) (4753288733130194225439025) := hBridge9.trans hBridge8
  have hInt11 : (2426447946953104849669502356280255006873466299275670092059532950470523530114849290809527150571115867887381265265466806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11533607687779084472323376230981437136576219872390448281902088209744657152821208979925854411084697289949323276145911761000386822715097590176025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5572678776395380060576776566842285145597853354372834346033863290612383528721596932181012904877834379249 : Int) * (354170840399571820849 : Int) * (11533607687779084472323376230981437136576219872390448281902088209744657152821208979925854411084697289949323276145911761000386822715097590176025390625 : Int) = (1973680325512809333864607172726898811512120858549643755028099906147148885213421046451196747954042390746700015976374551162401 : Int) * 2426447946953104849669502356280255006873466299275670092059532950470523530114849290809527150571115867887381265265466806640625 * 4753288733130194225439025 := rfl
  have hBridge15 : (q11EdgeS002G023082P06LogP5 * (q11EdgeS002G023082P06LogY ^ 2)) = N3.frac (1973680325512809333864607172726898811512120858549643755028099906147148885213421046451196747954042390746700015976374551162401) (11533607687779084472323376230981437136576219872390448281902088209744657152821208979925854411084697289949323276145911761000386822715097590176025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11533607687779084472323376230981437136576219872390448281902088209744657152821208979925854411084697289949323276145911761000386822715097590176025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11533607687779084472323376230981437136576219872390448281902088209744657152821208979925854411084697289949323276145911761000386822715097590176025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1973680325512809333864607172726898811512120858549643755028099906147148885213421046451196747954042390746700015976374551162401 : Int) * 11533607687779084472323376230981437136576219872390448281902088209744657152821208979925854411084697289949323276145911761000386822715097590176025390625 = (1973680325512809333864607172726898811512120858549643755028099906147148885213421046451196747954042390746700015976374551162401 : Int) * 11533607687779084472323376230981437136576219872390448281902088209744657152821208979925854411084697289949323276145911761000386822715097590176025390625 := rfl
  have hBridge19 : (q11EdgeS002G023082P06LogP5 * (q11EdgeS002G023082P06LogY ^ 2)) = q11EdgeS002G023082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P06LogY ^ 2) 5 q11EdgeS002G023082P06LogP5 q11EdgeS002G023082P06LogP6 q11EdgeS002G023082P06LogP5_exact hBridge19
def q11EdgeS002G023082P06LogPositive : QI := ⟨((743141037607 : Rat) / 1099511627776), ((743141037609 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G023082P06LogPositive_exact : logPos q11EdgeS002G023082P06LogArgument q11EdgeS002G023082P06LogK = q11EdgeS002G023082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G023082P06LogArgument q11EdgeS002G023082P06LogK q11EdgeS002G023082P06LogDown q11EdgeS002G023082P06LogUp q11EdgeS002G023082P06LogY q11EdgeS002G023082P06LogH0 q11EdgeS002G023082P06LogP6 q11EdgeS002G023082P06LogPositive
    q11EdgeS002G023082P06LogDown_exact q11EdgeS002G023082P06LogUp_exact q11EdgeS002G023082P06LogY_exact q11EdgeS002G023082P06LogH0_exact q11EdgeS002G023082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P06LogDown = N3.frac (1080692200569) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G023082P06LogUp = N3.frac (540346100285) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G023082P06LogY = N3.frac (-18819427207) (2180203828345) := rfl
  have hBridge7 : q11EdgeS002G023082P06LogH0 = N3.frac (240224313293646615459938128420281763872253347248482515874741865844470057258102473160803196402817456049207517470607544995612516) (240218346748357380117280733271745245680473163628291339113893762096581829481370079790143187906540470920850745261281213857421875) := rfl
  have hBridge8 : q11EdgeS002G023082P06LogP6 = N3.frac (1973680325512809333864607172726898811512120858549643755028099906147148885213421046451196747954042390746700015976374551162401) (11533607687779084472323376230981437136576219872390448281902088209744657152821208979925854411084697289949323276145911761000386822715097590176025390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1080692200569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1080692200568 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G023082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2180203828345 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2180203828344 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-18819427207 : Int) * 1 < (0 : Int) * 2180203828345 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18819427206 rfl
  have hBridge16 : q11EdgeS002G023082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G023082P06LogY) = N3.frac (18819427207) (2180203828345) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-18819427207) (2180203828345))
  have hInt18 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (240218346748357380117280733271745245680473163628291339113893762096581829481370079790143187906540470920850745261281213857421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (523724959219475442471929839770167801852120165953434388087117820102582358273847033814208292469562240766317942302991669751579836866748046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-18819427207 : Int) * (240224313293646615459938128420281763872253347248482515874741865844470057258102473160803196402817456049207517470607544995612516 : Int) * (523724959219475442471929839770167801852120165953434388087117820102582358273847033814208292469562240766317942302991669751579836866748046875 : Int) = (-4520883977381344895230226432529310557623434315604910448716926474175363826059981504596406960355747363826982685075279455109906879240122812 : Int) * 2180203828345 * 240218346748357380117280733271745245680473163628291339113893762096581829481370079790143187906540470920850745261281213857421875 := rfl
  have hBridge22 : (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogH0) = N3.frac (-4520883977381344895230226432529310557623434315604910448716926474175363826059981504596406960355747363826982685075279455109906879240122812) (523724959219475442471929839770167801852120165953434388087117820102582358273847033814208292469562240766317942302991669751579836866748046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (523724959219475442471929839770167801852120165953434388087117820102582358273847033814208292469562240766317942302991669751579836866748046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (523724959219475442471929839770167801852120165953434388087117820102582358273847033814208292469562240766317942302991669751579836866748046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4520883977381344895230226432529310557623434315604910448716926474175363826059981504596406960355747363826982685075279455109906879240122812 : Int) * (523724959219475442471929839770167801852120165953434388087117820102582358273847033814208292469562240766317942302991669751579836866748046875 : Int) = (-9041767954762689790460452865058621115246868631209820897433852948350727652119963009192813920711494727653965370150558910219813758480245624 : Int) * 1 * 523724959219475442471929839770167801852120165953434388087117820102582358273847033814208292469562240766317942302991669751579836866748046875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogH0)) = N3.frac (-9041767954762689790460452865058621115246868631209820897433852948350727652119963009192813920711494727653965370150558910219813758480245624) (523724959219475442471929839770167801852120165953434388087117820102582358273847033814208292469562240766317942302991669751579836866748046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11533607687779084472323376230981437136576219872390448281902088209744657152821208979925854411084697289949323276145911761000386822715097590176025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25145615635525283437178569055621506241793429191674122710813660493335188859490287535345640041291962435592961097695334438153604017909346573332054419076549072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18819427207 : Int) * (1973680325512809333864607172726898811512120858549643755028099906147148885213421046451196747954042390746700015976374551162401 : Int) * (25145615635525283437178569055621506241793429191674122710813660493335188859490287535345640041291962435592961097695334438153604017909346573332054419076549072265625 : Int) = (37143533215876380204735134680783947874107172095661364243533466423259800275865176043130062876156226954049771326133117897368102854844007 : Int) * 2180203828345 * 11533607687779084472323376230981437136576219872390448281902088209744657152821208979925854411084697289949323276145911761000386822715097590176025390625 := rfl
  have hBridge32 : ((-q11EdgeS002G023082P06LogY) * q11EdgeS002G023082P06LogP6) = N3.frac (37143533215876380204735134680783947874107172095661364243533466423259800275865176043130062876156226954049771326133117897368102854844007) (25145615635525283437178569055621506241793429191674122710813660493335188859490287535345640041291962435592961097695334438153604017909346573332054419076549072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2180203828345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-18819427207 : Int) * (-18819427207 : Int) * (4753288733130194225439025 : Int) = (354170840399571820849 : Int) * 2180203828345 * 2180203828345 := rfl
  have hBridge37 : (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) = N3.frac (354170840399571820849) (4753288733130194225439025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G023082P06LogY ^ 2) = (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogY) := pow_two q11EdgeS002G023082P06LogY
  have hBridge39 : (q11EdgeS002G023082P06LogY ^ 2) = N3.frac (354170840399571820849) (4753288733130194225439025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4753288733130194225439025 - (354170840399571820849 : Int) * 1) * (4753288733130194225439025 : Int) = (4752934562289794653618176 : Int) * 1 * 4753288733130194225439025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G023082P06LogY ^ 2)) = N3.frac (4752934562289794653618176) (4753288733130194225439025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25145615635525283437178569055621506241793429191674122710813660493335188859490287535345640041291962435592961097695334438153604017909346573332054419076549072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4753288733130194225439025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25143742018263212799831103912791772760046248770267930885081793156505716917455764163599579919122708380903729711950026798845480937827600343486182509772800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4752934562289794653618176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (37143533215876380204735134680783947874107172095661364243533466423259800275865176043130062876156226954049771326133117897368102854844007 : Int) * 4753288733130194225439025 * (25143742018263212799831103912791772760046248770267930885081793156505716917455764163599579919122708380903729711950026798845480937827600343486182509772800000000000 : Int) = (37143533215876380204735134680783947874107172095661364243533466423259800275865176043130062876156226954049771326133117897368102854844007 : Int) * 25145615635525283437178569055621506241793429191674122710813660493335188859490287535345640041291962435592961097695334438153604017909346573332054419076549072265625 * (4752934562289794653618176 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G023082P06LogY) * q11EdgeS002G023082P06LogP6) / ((1 : Rat) - (q11EdgeS002G023082P06LogY ^ 2))) = N3.frac (37143533215876380204735134680783947874107172095661364243533466423259800275865176043130062876156226954049771326133117897368102854844007) (25143742018263212799831103912791772760046248770267930885081793156505716917455764163599579919122708380903729711950026798845480937827600343486182509772800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25143742018263212799831103912791772760046248770267930885081793156505716917455764163599579919122708380903729711950026798845480937827600343486182509772800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12571871009131606399915551956395886380023124385133965442540896578252858458727882081799789959561354190451864855975013399422740468913800171743091254886400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (37143533215876380204735134680783947874107172095661364243533466423259800275865176043130062876156226954049771326133117897368102854844007 : Int) * (12571871009131606399915551956395886380023124385133965442540896578252858458727882081799789959561354190451864855975013399422740468913800171743091254886400000000000 : Int) = (37143533215876380204735134680783947874107172095661364243533466423259800275865176043130062876156226954049771326133117897368102854844007 : Int) * 1 * 25143742018263212799831103912791772760046248770267930885081793156505716917455764163599579919122708380903729711950026798845480937827600343486182509772800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G023082P06LogY) * q11EdgeS002G023082P06LogP6) / ((1 : Rat) - (q11EdgeS002G023082P06LogY ^ 2)))) = N3.frac (37143533215876380204735134680783947874107172095661364243533466423259800275865176043130062876156226954049771326133117897368102854844007) (12571871009131606399915551956395886380023124385133965442540896578252858458727882081799789959561354190451864855975013399422740468913800171743091254886400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G023082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G023082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G023082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G023082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((540346100285 : Int) * 1099511627776 - (1080692200569 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G023082P06LogUp - q11EdgeS002G023082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1080692200569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1080692200569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1080692200569 : Int) = (1 : Int) * 1099511627776 * (1080692200569 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G023082P06LogUp - q11EdgeS002G023082P06LogDown) / q11EdgeS002G023082P06LogDown) = N3.frac (1) (1080692200569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (523724959219475442471929839770167801852120165953434388087117820102582358273847033814208292469562240766317942302991669751579836866748046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12571871009131606399915551956395886380023124385133965442540896578252858458727882081799789959561354190451864855975013399422740468913800171743091254886400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (82974348660268602239442642912212850108152620941884171920769917416468865827604021739878613733104937656982308049435088436190087094831081133504402282250240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9041767954762689790460452865058621115246868631209820897433852948350727652119963009192813920711494727653965370150558910219813758480245624 : Int) * 12571871009131606399915551956395886380023124385133965442540896578252858458727882081799789959561354190451864855975013399422740468913800171743091254886400000000000 - (37143533215876380204735134680783947874107172095661364243533466423259800275865176043130062876156226954049771326133117897368102854844007 : Int) * 523724959219475442471929839770167801852120165953434388087117820102582358273847033814208292469562240766317942302991669751579836866748046875) * (82974348660268602239442642912212850108152620941884171920769917416468865827604021739878613733104937656982308049435088436190087094831081133504402282250240000000000 : Int) = (-1432497713879863227523680300110170979013443581938979129444059304679753451509086683287455654097454103882303326328457447673758673518000119388788418160283268332507 : Int) * 523724959219475442471929839770167801852120165953434388087117820102582358273847033814208292469562240766317942302991669751579836866748046875 * 12571871009131606399915551956395886380023124385133965442540896578252858458727882081799789959561354190451864855975013399422740468913800171743091254886400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082P06LogY) * q11EdgeS002G023082P06LogP6) / ((1 : Rat) - (q11EdgeS002G023082P06LogY ^ 2))))) = N3.frac (-1432497713879863227523680300110170979013443581938979129444059304679753451509086683287455654097454103882303326328457447673758673518000119388788418160283268332507) (82974348660268602239442642912212850108152620941884171920769917416468865827604021739878613733104937656982308049435088436190087094831081133504402282250240000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G023082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (82974348660268602239442642912212850108152620941884171920769917416468865827604021739878613733104937656982308049435088436190087094831081133504402282250240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4051481868177177843722785298447893071687139694427938082068843623851018839238477624017510436186764534032339260226322677548344096427298883471894642688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1432497713879863227523680300110170979013443581938979129444059304679753451509086683287455654097454103882303326328457447673758673518000119388788418160283268332507 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 82974348660268602239442642912212850108152620941884171920769917416468865827604021739878613733104937656982308049435088436190087094831081133504402282250240000000000) * (4051481868177177843722785298447893071687139694427938082068843623851018839238477624017510436186764534032339260226322677548344096427298883471894642688000000000000000000000 : Int) = (2738327056581210634352334682691990402359302097437008777911896435670354544498203294421527867685714410739026395532140048152233909505750650566130853907020911301608623233521 : Int) * 82974348660268602239442642912212850108152620941884171920769917416468865827604021739878613733104937656982308049435088436190087094831081133504402282250240000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082P06LogY) * q11EdgeS002G023082P06LogP6) / ((1 : Rat) - (q11EdgeS002G023082P06LogY ^ 2))))) + ((q11EdgeS002G023082P06LogK : Rat) * L2.lo)) = N3.frac (2738327056581210634352334682691990402359302097437008777911896435670354544498203294421527867685714410739026395532140048152233909505750650566130853907020911301608623233521) (4051481868177177843722785298447893071687139694427938082068843623851018839238477624017510436186764534032339260226322677548344096427298883471894642688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (523724959219475442471929839770167801852120165953434388087117820102582358273847033814208292469562240766317942302991669751579836866748046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12571871009131606399915551956395886380023124385133965442540896578252858458727882081799789959561354190451864855975013399422740468913800171743091254886400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (414871743301343011197213214561064250540763104709420859603849587082344329138020108699393068665524688284911540247175442180950435474155405667522011411251200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9041767954762689790460452865058621115246868631209820897433852948350727652119963009192813920711494727653965370150558910219813758480245624 : Int) * 12571871009131606399915551956395886380023124385133965442540896578252858458727882081799789959561354190451864855975013399422740468913800171743091254886400000000000 + (37143533215876380204735134680783947874107172095661364243533466423259800275865176043130062876156226954049771326133117897368102854844007 : Int) * 523724959219475442471929839770167801852120165953434388087117820102582358273847033814208292469562240766317942302991669751579836866748046875) * (414871743301343011197213214561064250540763104709420859603849587082344329138020108699393068665524688284911540247175442180950435474155405667522011411251200000000000 : Int) = (-7162488569399316137618399049077662647226124397176006715479736832325408943895393343228494335340452312309897785058137412057814400305093072158160864506627921958073 : Int) * 523724959219475442471929839770167801852120165953434388087117820102582358273847033814208292469562240766317942302991669751579836866748046875 * 12571871009131606399915551956395886380023124385133965442540896578252858458727882081799789959561354190451864855975013399422740468913800171743091254886400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P06LogY) * q11EdgeS002G023082P06LogP6) / ((1 : Rat) - (q11EdgeS002G023082P06LogY ^ 2))))) = N3.frac (-7162488569399316137618399049077662647226124397176006715479736832325408943895393343228494335340452312309897785058137412057814400305093072158160864506627921958073) (414871743301343011197213214561064250540763104709420859603849587082344329138020108699393068665524688284911540247175442180950435474155405667522011411251200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (414871743301343011197213214561064250540763104709420859603849587082344329138020108699393068665524688284911540247175442180950435474155405667522011411251200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1080692200569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (414871743301343011197213214561064250540763104709420859603849587082344329138020108699393068665524688284911540247175442180950435474155405667522011411251200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7162488569399316137618399049077662647226124397176006715479736832325408943895393343228494335340452312309897785058137412057814400305093072158160864506627921958073 : Int) * 1080692200569 + (1 : Int) * 414871743301343011197213214561064250540763104709420859603849587082344329138020108699393068665524688284911540247175442180950435474155405667522011411251200000000000) * (414871743301343011197213214561064250540763104709420859603849587082344329138020108699393068665524688284911540247175442180950435474155405667522011411251200000000000 : Int) = (-7162488569015421682672849274282216365016948356149947734610259566283221332377201967197308752861325996569947210205390567807469586303007893504175077421827921958073 : Int) * 414871743301343011197213214561064250540763104709420859603849587082344329138020108699393068665524688284911540247175442180950435474155405667522011411251200000000000 * 1080692200569 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P06LogY) * q11EdgeS002G023082P06LogP6) / ((1 : Rat) - (q11EdgeS002G023082P06LogY ^ 2))))) + ((q11EdgeS002G023082P06LogUp - q11EdgeS002G023082P06LogDown) / q11EdgeS002G023082P06LogDown)) = N3.frac (-7162488569015421682672849274282216365016948356149947734610259566283221332377201967197308752861325996569947210205390567807469586303007893504175077421827921958073) (414871743301343011197213214561064250540763104709420859603849587082344329138020108699393068665524688284911540247175442180950435474155405667522011411251200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G023082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (414871743301343011197213214561064250540763104709420859603849587082344329138020108699393068665524688284911540247175442180950435474155405667522011411251200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4051481868177177843722785298447893071687139694427938082068843623851018839238477624017510436186764534032339260226322677548344096427298883471894642688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7162488569015421682672849274282216365016948356149947734610259566283221332377201967197308752861325996569947210205390567807469586303007893504175077421827921958073 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 414871743301343011197213214561064250540763104709420859603849587082344329138020108699393068665524688284911540247175442180950435474155405667522011411251200000000000) * (4051481868177177843722785298447893071687139694427938082068843623851018839238477624017510436186764534032339260226322677548344096427298883471894642688000000000000000000000 : Int) = (2738327056584959603642963823019822253348047046344294052942665967524113985755743148291862963845518752843918607349546506734716676317607761363208172743483253346256904594959 : Int) * 414871743301343011197213214561064250540763104709420859603849587082344329138020108699393068665524688284911540247175442180950435474155405667522011411251200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P06LogY) * q11EdgeS002G023082P06LogP6) / ((1 : Rat) - (q11EdgeS002G023082P06LogY ^ 2))))) + ((q11EdgeS002G023082P06LogUp - q11EdgeS002G023082P06LogDown) / q11EdgeS002G023082P06LogDown)) + ((q11EdgeS002G023082P06LogK : Rat) * L2.hi)) = N3.frac (2738327056584959603642963823019822253348047046344294052942665967524113985755743148291862963845518752843918607349546506734716676317607761363208172743483253346256904594959) (4051481868177177843722785298447893071687139694427938082068843623851018839238477624017510436186764534032339260226322677548344096427298883471894642688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4051481868177177843722785298447893071687139694427938082068843623851018839238477624017510436186764534032339260226322677548344096427298883471894642688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (743141037607 : Int) * 4051481868177177843722785298447893071687139694427938082068843623851018839238477624017510436186764534032339260226322677548344096427298883471894642688000000000000000000000 ≤ (2738327056581210634352334682691990402359302097437008777911896435670354544498203294421527867685714410739026395532140048152233909505750650566130853907020911301608623233521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1535021612335492115958397018878013373161656428119752463771841592471542125355156611282845472147105742941097821390812167716423533121143724180575972486612218766967277879296 rfl
  have hInt115 : (2738327056581210634352334682691990402359302097437008777911896435670354544498203294421527867685714410739026395532140048152233909505750650566130853907020911301608623233521 : Int) * 1099511627776 < ((743141037607 : Int)+1) * 4051481868177177843722785298447893071687139694427938082068843623851018839238477624017510436186764534032339260226322677548344096427298883471894642688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2516460255841685727764388279569879698525483266308185618297002031379476713883321012734664964039658791091241438835510509831920563306155159291318670201387781233032722120703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082P06LogY) * q11EdgeS002G023082P06LogP6) / ((1 : Rat) - (q11EdgeS002G023082P06LogY ^ 2))))) + ((q11EdgeS002G023082P06LogK : Rat) * L2.lo))) = N3.frac (743141037607) 1099511627776 := root129_rdn_cert (743141037607 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4051481868177177843722785298447893071687139694427938082068843623851018839238477624017510436186764534032339260226322677548344096427298883471894642688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((743141037609 : Int)-1) * 4051481868177177843722785298447893071687139694427938082068843623851018839238477624017510436186764534032339260226322677548344096427298883471894642688000000000000000000000 < (2738327056584959603642963823019822253348047046344294052942665967524113985755743148291862963845518752843918607349546506734716676317607761363208172743483253346256904594959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1605575071380196377229536477884154129821701987969070836135524010826420448281994204513293845383151157290317127805641986941321266708712497917137372635128127882504053981183 rfl
  have hInt119 : (2738327056584959603642963823019822253348047046344294052942665967524113985755743148291862963845518752843918607349546506734716676317607761363208172743483253346256904594959 : Int) * 1099511627776 ≤ (743141037609 : Int) * 4051481868177177843722785298447893071687139694427938082068843623851018839238477624017510436186764534032339260226322677548344096427298883471894642688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2445906796796981466493248820563738941865437706458867245933319613024598390956483419504216590803613376742022132420680690607022829718586385554757270052871872117495946018816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P06LogY) * q11EdgeS002G023082P06LogP6) / ((1 : Rat) - (q11EdgeS002G023082P06LogY ^ 2))))) + ((q11EdgeS002G023082P06LogUp - q11EdgeS002G023082P06LogDown) / q11EdgeS002G023082P06LogDown)) + ((q11EdgeS002G023082P06LogK : Rat) * L2.hi))) = N3.frac (743141037609) 1099511627776 := root129_rup_cert (743141037609 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G023082P06LogPositive.lo = N3.frac (743141037607) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G023082P06LogPositive.hi = N3.frac (743141037609) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (743141037607 : Int) * 1099511627776 = (743141037607 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082P06LogY) * q11EdgeS002G023082P06LogP6) / ((1 : Rat) - (q11EdgeS002G023082P06LogY ^ 2))))) + ((q11EdgeS002G023082P06LogK : Rat) * L2.lo))) = q11EdgeS002G023082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (743141037609 : Int) * 1099511627776 = (743141037609 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G023082P06LogY * q11EdgeS002G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P06LogY) * q11EdgeS002G023082P06LogP6) / ((1 : Rat) - (q11EdgeS002G023082P06LogY ^ 2))))) + ((q11EdgeS002G023082P06LogUp - q11EdgeS002G023082P06LogDown) / q11EdgeS002G023082P06LogDown)) + ((q11EdgeS002G023082P06LogK : Rat) * L2.hi))) = q11EdgeS002G023082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G023082P06LogValue : QI := ⟨((743141037607 : Rat) / 1099511627776), ((743141037609 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G023082P06LogValue_exact : logI q11EdgeS002G023082P06LogArgument = q11EdgeS002G023082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G023082P06LogArgument q11EdgeS002G023082P06LogK q11EdgeS002G023082P06LogPositive q11EdgeS002G023082P06LogValue q11EdgeS002G023082P06LogK_exact q11EdgeS002G023082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P06LogArgument = N3.frac (49768159045451146060230330741356369873997681) (25317416714321952595474113293215092025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25317416714321952595474113293215092025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25317416714321952595474113293215092024999999 rfl
  have hInt7 : (0 : Int) * 25317416714321952595474113293215092025000000 < (49768159045451146060230330741356369873997681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49768159045451146060230330741356369873997680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G023082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082P06LogPositive.lo = N3.frac (743141037607) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G023082P06LogPositive.hi = N3.frac (743141037609) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G023082P06LogValue.lo = N3.frac (743141037607) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G023082P06LogValue.hi = N3.frac (743141037609) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (743141037607 : Int) * 1099511627776 = (743141037607 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G023082P06LogPositive.lo = q11EdgeS002G023082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (743141037609 : Int) * 1099511627776 = (743141037609 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G023082P06LogPositive.hi = q11EdgeS002G023082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G023082P06AtanMagnitude : Rat := ((2331868628715214884403 : Rat) / 303618424850000000000)
def q11EdgeS002G023082P06AtanReduced : Rat := ((303618424850000000000 : Rat) / 2331868628715214884403)
def q11EdgeS002G023082P06AtanRatio : Rat := ((-1117394929315214884403 : Rat) / 9631092939710859537612)
def q11EdgeS002G023082P06AtanDown : Rat := ((-63782414171 : Rat) / 549755813888)
def q11EdgeS002G023082P06AtanUp : Rat := ((-127564828341 : Rat) / 1099511627776)
def q11EdgeS002G023082P06AtanIndex : Nat := 1
theorem q11EdgeS002G023082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G023082P06AtanArgument = q11EdgeS002G023082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G023082P06AtanArgument = N3.frac (2331868628715214884403) (303618424850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (303618424850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303618424849999999999 rfl
  have hInt5 : (0 : Int) * 303618424850000000000 ≤ (2331868628715214884403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2331868628715214884403 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G023082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G023082P06AtanMagnitude = N3.frac (2331868628715214884403) (303618424850000000000) := rfl
  have hInt8 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2331868628715214884403 : Int) * 303618424850000000000 = (2331868628715214884403 : Int) * 303618424850000000000 := rfl
  have hBridge11 : q11EdgeS002G023082P06AtanArgument = q11EdgeS002G023082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G023082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G023082P06AtanMagnitude = q11EdgeS002G023082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G023082P06AtanMagnitude = N3.frac (2331868628715214884403) (303618424850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (303618424850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303618424849999999999 rfl
  have hInt5 : (1 : Int) * 303618424850000000000 < (2331868628715214884403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2028250203865214884402 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G023082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2331868628715214884403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2331868628715214884403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 303618424850000000000 * (2331868628715214884403 : Int) = (303618424850000000000 : Int) * 1 * (2331868628715214884403 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G023082P06AtanMagnitude) = N3.frac (303618424850000000000) (2331868628715214884403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G023082P06AtanReduced = N3.frac (303618424850000000000) (2331868628715214884403) := rfl
  have hInt14 : (2331868628715214884403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2331868628715214884403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (303618424850000000000 : Int) * 2331868628715214884403 = (303618424850000000000 : Int) * 2331868628715214884403 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G023082P06AtanMagnitude) = q11EdgeS002G023082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G023082P06AtanIndex_exact : atIdx q11EdgeS002G023082P06AtanReduced = q11EdgeS002G023082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G023082P06AtanReduced = N3.frac (303618424850000000000) (2331868628715214884403) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2331868628715214884403 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2331868628715214884402 rfl
  have hInt12 : (1 : Int) * 2331868628715214884403 ≤ (303618424850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97078770084785115597 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G023082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2331868628715214884403 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2331868628715214884402 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (303618424850000000000 : Int) * 8 < (3 : Int) * 2331868628715214884403 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4566658487345644653208 rfl
  have hBridge25 : q11EdgeS002G023082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G023082P06AtanIndex]
theorem q11EdgeS002G023082P06AtanRatio_exact : (q11EdgeS002G023082P06AtanReduced - (q11EdgeS002G023082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G023082P06AtanReduced * ((q11EdgeS002G023082P06AtanIndex : Rat) / 4)) = q11EdgeS002G023082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G023082P06AtanReduced = N3.frac (303618424850000000000) (2331868628715214884403) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G023082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G023082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G023082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G023082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2331868628715214884403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9327474514860859537612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((303618424850000000000 : Int) * 4 - (1 : Int) * 2331868628715214884403) * (9327474514860859537612 : Int) = (-1117394929315214884403 : Int) * 2331868628715214884403 * 4 := rfl
  have hBridge16 : (q11EdgeS002G023082P06AtanReduced - ((q11EdgeS002G023082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1117394929315214884403) (9327474514860859537612) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2331868628715214884403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2331868628715214884403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (303618424850000000000 : Int) * (1 : Int) * (2331868628715214884403 : Int) = (75904606212500000000 : Int) * 2331868628715214884403 * 4 := rfl
  have hBridge22 : (q11EdgeS002G023082P06AtanReduced * ((q11EdgeS002G023082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (75904606212500000000) (2331868628715214884403) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2331868628715214884403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2331868628715214884403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2331868628715214884403 + (75904606212500000000 : Int) * 1) * (2331868628715214884403 : Int) = (2407773234927714884403 : Int) * 1 * 2331868628715214884403 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G023082P06AtanReduced * ((q11EdgeS002G023082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2407773234927714884403) (2331868628715214884403) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9327474514860859537612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2331868628715214884403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9631092939710859537612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2407773234927714884403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1117394929315214884403 : Int) * 2331868628715214884403 * (9631092939710859537612 : Int) = (-1117394929315214884403 : Int) * 9327474514860859537612 * (2407773234927714884403 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082P06AtanReduced - ((q11EdgeS002G023082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082P06AtanReduced * ((q11EdgeS002G023082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1117394929315214884403) (9631092939710859537612) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G023082P06AtanRatio = N3.frac (-1117394929315214884403) (9631092939710859537612) := rfl
  have hInt35 : (9631092939710859537612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9631092939710859537612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1117394929315214884403 : Int) * 9631092939710859537612 = (-1117394929315214884403 : Int) * 9631092939710859537612 := rfl
  have hBridge38 : ((q11EdgeS002G023082P06AtanReduced - ((q11EdgeS002G023082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082P06AtanReduced * ((q11EdgeS002G023082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G023082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G023082P06AtanDown_exact : rdn q11EdgeS002G023082P06AtanRatio = q11EdgeS002G023082P06AtanDown := by
  have hBridge1 : q11EdgeS002G023082P06AtanRatio = N3.frac (-1117394929315214884403) (9631092939710859537612) := rfl
  have hInt2 : 0 < (9631092939710859537612 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-127564828342 : Int) * 9631092939710859537612 ≤ (-1117394929315214884403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43573475582068621576 rfl
  have hInt4 : (-1117394929315214884403 : Int) * 1099511627776 < ((-127564828342 : Int)+1) * 9631092939710859537612 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9587519464128790916035 rfl
  have hBridge5 : (rdn q11EdgeS002G023082P06AtanRatio) = N3.frac (-127564828342) 1099511627776 := root129_rdn_cert (-127564828342 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082P06AtanDown = N3.frac (-63782414171) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-127564828342 : Int) * 549755813888 = (-63782414171 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G023082P06AtanRatio) = q11EdgeS002G023082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G023082P06AtanUp_exact : rup q11EdgeS002G023082P06AtanRatio = q11EdgeS002G023082P06AtanUp := by
  have hBridge1 : q11EdgeS002G023082P06AtanRatio = N3.frac (-1117394929315214884403) (9631092939710859537612) := rfl
  have hInt2 : 0 < (9631092939710859537612 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-127564828341 : Int)-1) * 9631092939710859537612 < (-1117394929315214884403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43573475582068621575 rfl
  have hInt4 : (-1117394929315214884403 : Int) * 1099511627776 ≤ (-127564828341 : Int) * 9631092939710859537612 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9587519464128790916036 rfl
  have hBridge5 : (rup q11EdgeS002G023082P06AtanRatio) = N3.frac (-127564828341) 1099511627776 := root129_rup_cert (-127564828341 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082P06AtanUp = N3.frac (-127564828341) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-127564828341 : Int) * 1099511627776 = (-127564828341 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G023082P06AtanRatio) = q11EdgeS002G023082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G023082P06AtanH0 : Rat := ((1242699630961654958799789632499857270460204246353201452517151815171801092790684725623442980322254535056451498328888365051 : Rat) / (495 * 2 ^ 390))
def q11EdgeS002G023082P06AtanH1 : Rat := ((1365697437368131265725713049653980875579802766672070736820725469274832721022521393625990534608269 : Rat) / (495 * 2 ^ 312))
def q11EdgeS002G023082P06AtanH2 : Rat := ((2707085870502821522965288129685976678804575041475950148972822764506569131 : Rat) / (495 * 2 ^ 234))
def q11EdgeS002G023082P06AtanH3 : Rat := ((8949409703341398978092596616517042582472462567759 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G023082P06AtanH4 : Rat := ((3287932236722901395886815 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G023082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082P06AtanP1 : Rat := ((4068196357480981617241 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G023082P06AtanP2 : Rat := ((16550221603021526775318952498197767828452081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G023082P06AtanP3 : Rat := ((67329551240915227772248749506754101561421776381254039573051928521 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G023082P06AtanP4 : Rat := ((273909835109120435412853773104062664024082571236208936181794315530467327739104513230561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G023082P06AtanP5 : Rat := ((1114318993469140048289825899449568806989128605300048244750134486906851294680814845271292630157034311285702201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G023082P06AtanP6 : Rat := ((4533268470303029287976624101756945423217590187191885221699293463709759708825929506762864339860062833739992531129605419637293247441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G023082P06AtanH6_exact : hsum (-q11EdgeS002G023082P06AtanDown ^ 2) 6 0 = q11EdgeS002G023082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G023082P06AtanDown = N3.frac (-63782414171) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63782414171 : Int) * (-63782414171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4068196357480981617241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P06AtanDown ^ 2) = (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) := pow_two q11EdgeS002G023082P06AtanDown
  have hBridge8 : (q11EdgeS002G023082P06AtanDown ^ 2) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P06AtanDown ^ 2)) = N3.frac (-4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G023082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G023082P06AtanH5_exact : hsum (-q11EdgeS002G023082P06AtanDown ^ 2) 5 1 = q11EdgeS002G023082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G023082P06AtanDown = N3.frac (-63782414171) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63782414171 : Int) * (-63782414171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4068196357480981617241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P06AtanDown ^ 2) = (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) := pow_two q11EdgeS002G023082P06AtanDown
  have hBridge8 : (q11EdgeS002G023082P06AtanDown ^ 2) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P06AtanDown ^ 2)) = N3.frac (-4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4068196357480981617241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P06AtanDown ^ 2)) * q11EdgeS002G023082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082P06AtanDown ^ 2)) * q11EdgeS002G023082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082P06AtanDown ^ 2)) * q11EdgeS002G023082P06AtanH6)) = q11EdgeS002G023082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P06AtanDown ^ 2) 5 0 q11EdgeS002G023082P06AtanH6 q11EdgeS002G023082P06AtanH5 q11EdgeS002G023082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7baec109697b8434 : q11EdgeS002G023082P06AtanH4 = N3.frac (3287932236722901395886815) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G023082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P06AtanH4_exact : hsum (-q11EdgeS002G023082P06AtanDown ^ 2) 4 2 = q11EdgeS002G023082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G023082P06AtanDown = N3.frac (-63782414171) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63782414171 : Int) * (-63782414171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4068196357480981617241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P06AtanDown ^ 2) = (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) := pow_two q11EdgeS002G023082P06AtanDown
  have hBridge8 : (q11EdgeS002G023082P06AtanDown ^ 2) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P06AtanDown ^ 2)) = N3.frac (-4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P06AtanH4 = N3.frac (3287932236722901395886815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7baec109697b8434
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4068196357480981617241 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4068196357480981617241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P06AtanDown ^ 2)) * q11EdgeS002G023082P06AtanH5) = N3.frac (-4068196357480981617241) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4068196357480981617241 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3287932236722901395886815 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082P06AtanDown ^ 2)) * q11EdgeS002G023082P06AtanH5)) = N3.frac (3287932236722901395886815) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3287932236722901395886815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3287932236722901395886815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082P06AtanDown ^ 2)) * q11EdgeS002G023082P06AtanH5)) = q11EdgeS002G023082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P06AtanDown ^ 2) 4 1 q11EdgeS002G023082P06AtanH5 q11EdgeS002G023082P06AtanH4 q11EdgeS002G023082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_20ab8924ede54549 : q11EdgeS002G023082P06AtanH3 = N3.frac (8949409703341398978092596616517042582472462567759) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G023082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P06AtanH3_exact : hsum (-q11EdgeS002G023082P06AtanDown ^ 2) 3 3 = q11EdgeS002G023082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G023082P06AtanDown = N3.frac (-63782414171) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63782414171 : Int) * (-63782414171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4068196357480981617241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P06AtanDown ^ 2) = (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) := pow_two q11EdgeS002G023082P06AtanDown
  have hBridge8 : (q11EdgeS002G023082P06AtanDown ^ 2) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P06AtanDown ^ 2)) = N3.frac (-4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P06AtanH3 = N3.frac (8949409703341398978092596616517042582472462567759) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_20ab8924ede54549
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P06AtanH4 = N3.frac (3287932236722901395886815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7baec109697b8434
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4068196357480981617241 : Int) * (3287932236722901395886815 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-13375953949080404041814755130708371664088577415 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P06AtanDown ^ 2)) * q11EdgeS002G023082P06AtanH4) = N3.frac (-13375953949080404041814755130708371664088577415) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-13375953949080404041814755130708371664088577415 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8949409703341398978092596616517042582472462567759 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082P06AtanDown ^ 2)) * q11EdgeS002G023082P06AtanH4)) = N3.frac (8949409703341398978092596616517042582472462567759) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8949409703341398978092596616517042582472462567759 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8949409703341398978092596616517042582472462567759 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082P06AtanDown ^ 2)) * q11EdgeS002G023082P06AtanH4)) = q11EdgeS002G023082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P06AtanDown ^ 2) 3 2 q11EdgeS002G023082P06AtanH4 q11EdgeS002G023082P06AtanH3 q11EdgeS002G023082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_35d37ee6660e8a78 : q11EdgeS002G023082P06AtanH2 = N3.frac (2707085870502821522965288129685976678804575041475950148972822764506569131) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G023082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P06AtanH2_exact : hsum (-q11EdgeS002G023082P06AtanDown ^ 2) 2 4 = q11EdgeS002G023082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G023082P06AtanDown = N3.frac (-63782414171) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63782414171 : Int) * (-63782414171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4068196357480981617241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P06AtanDown ^ 2) = (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) := pow_two q11EdgeS002G023082P06AtanDown
  have hBridge8 : (q11EdgeS002G023082P06AtanDown ^ 2) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P06AtanDown ^ 2)) = N3.frac (-4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P06AtanH2 = N3.frac (2707085870502821522965288129685976678804575041475950148972822764506569131) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_35d37ee6660e8a78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P06AtanH3 = N3.frac (8949409703341398978092596616517042582472462567759) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_20ab8924ede54549
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4068196357480981617241 : Int) * (8949409703341398978092596616517042582472462567759 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-5201136565248347371775038355145080073212822300704585374307365623590417 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P06AtanDown ^ 2)) * q11EdgeS002G023082P06AtanH3) = N3.frac (-5201136565248347371775038355145080073212822300704585374307365623590417) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-5201136565248347371775038355145080073212822300704585374307365623590417 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2707085870502821522965288129685976678804575041475950148972822764506569131 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082P06AtanDown ^ 2)) * q11EdgeS002G023082P06AtanH3)) = N3.frac (2707085870502821522965288129685976678804575041475950148972822764506569131) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2707085870502821522965288129685976678804575041475950148972822764506569131 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2707085870502821522965288129685976678804575041475950148972822764506569131 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082P06AtanDown ^ 2)) * q11EdgeS002G023082P06AtanH3)) = q11EdgeS002G023082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P06AtanDown ^ 2) 2 3 q11EdgeS002G023082P06AtanH3 q11EdgeS002G023082P06AtanH2 q11EdgeS002G023082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0faa10a2a2278712 : q11EdgeS002G023082P06AtanH1 = N3.frac (1365697437368131265725713049653980875579802766672070736820725469274832721022521393625990534608269) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G023082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P06AtanH1_exact : hsum (-q11EdgeS002G023082P06AtanDown ^ 2) 1 5 = q11EdgeS002G023082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G023082P06AtanDown = N3.frac (-63782414171) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63782414171 : Int) * (-63782414171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4068196357480981617241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P06AtanDown ^ 2) = (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) := pow_two q11EdgeS002G023082P06AtanDown
  have hBridge8 : (q11EdgeS002G023082P06AtanDown ^ 2) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P06AtanDown ^ 2)) = N3.frac (-4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P06AtanH1 = N3.frac (1365697437368131265725713049653980875579802766672070736820725469274832721022521393625990534608269) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0faa10a2a2278712
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P06AtanH2 = N3.frac (2707085870502821522965288129685976678804575041475950148972822764506569131) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_35d37ee6660e8a78
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4068196357480981617241 : Int) * (2707085870502821522965288129685976678804575041475950148972822764506569131 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-11012956877767810817953284400613260785221632503115618809203692016832336609532085880996747987571 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P06AtanDown ^ 2)) * q11EdgeS002G023082P06AtanH2) = N3.frac (-11012956877767810817953284400613260785221632503115618809203692016832336609532085880996747987571) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-11012956877767810817953284400613260785221632503115618809203692016832336609532085880996747987571 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1365697437368131265725713049653980875579802766672070736820725469274832721022521393625990534608269 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082P06AtanDown ^ 2)) * q11EdgeS002G023082P06AtanH2)) = N3.frac (1365697437368131265725713049653980875579802766672070736820725469274832721022521393625990534608269) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1365697437368131265725713049653980875579802766672070736820725469274832721022521393625990534608269 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1365697437368131265725713049653980875579802766672070736820725469274832721022521393625990534608269 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082P06AtanDown ^ 2)) * q11EdgeS002G023082P06AtanH2)) = q11EdgeS002G023082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P06AtanDown ^ 2) 1 4 q11EdgeS002G023082P06AtanH2 q11EdgeS002G023082P06AtanH1 q11EdgeS002G023082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c0f6a829ff717b4f : q11EdgeS002G023082P06AtanH0 = N3.frac (1242699630961654958799789632499857270460204246353201452517151815171801092790684725623442980322254535056451498328888365051) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G023082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P06AtanH0_exact : hsum (-q11EdgeS002G023082P06AtanDown ^ 2) 0 6 = q11EdgeS002G023082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G023082P06AtanDown = N3.frac (-63782414171) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-63782414171 : Int) * (-63782414171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4068196357480981617241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P06AtanDown ^ 2) = (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) := pow_two q11EdgeS002G023082P06AtanDown
  have hBridge8 : (q11EdgeS002G023082P06AtanDown ^ 2) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P06AtanDown ^ 2)) = N3.frac (-4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P06AtanH0 = N3.frac (1242699630961654958799789632499857270460204246353201452517151815171801092790684725623442980322254535056451498328888365051) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c0f6a829ff717b4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P06AtanH1 = N3.frac (1365697437368131265725713049653980875579802766672070736820725469274832721022521393625990534608269) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0faa10a2a2278712
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4068196357480981617241 : Int) * (1365697437368131265725713049653980875579802766672070736820725469274832721022521393625990534608269 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-5555925340122142645210357872692414884721893735143897923450119874703372930346906546160974632499592444302476404031565829 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P06AtanDown ^ 2)) * q11EdgeS002G023082P06AtanH1) = N3.frac (-5555925340122142645210357872692414884721893735143897923450119874703372930346906546160974632499592444302476404031565829) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-5555925340122142645210357872692414884721893735143897923450119874703372930346906546160974632499592444302476404031565829 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1242699630961654958799789632499857270460204246353201452517151815171801092790684725623442980322254535056451498328888365051 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082P06AtanDown ^ 2)) * q11EdgeS002G023082P06AtanH1)) = N3.frac (1242699630961654958799789632499857270460204246353201452517151815171801092790684725623442980322254535056451498328888365051) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1242699630961654958799789632499857270460204246353201452517151815171801092790684725623442980322254535056451498328888365051 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1242699630961654958799789632499857270460204246353201452517151815171801092790684725623442980322254535056451498328888365051 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082P06AtanDown ^ 2)) * q11EdgeS002G023082P06AtanH1)) = q11EdgeS002G023082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P06AtanDown ^ 2) 0 5 q11EdgeS002G023082P06AtanH1 q11EdgeS002G023082P06AtanH0 q11EdgeS002G023082P06AtanH1_exact hBridge33
theorem q11EdgeS002G023082P06AtanP0_exact : (q11EdgeS002G023082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G023082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G023082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e704b3ac867ec8ab : q11EdgeS002G023082P06AtanP1 = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G023082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P06AtanP1_exact : (q11EdgeS002G023082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G023082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G023082P06AtanP1 = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e704b3ac867ec8ab
  have hBridge2 : q11EdgeS002G023082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082P06AtanDown = N3.frac (-63782414171) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63782414171 : Int) * (-63782414171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4068196357480981617241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P06AtanDown ^ 2) = (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) := pow_two q11EdgeS002G023082P06AtanDown
  have hBridge10 : (q11EdgeS002G023082P06AtanDown ^ 2) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4068196357480981617241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4068196357480981617241 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P06AtanP0 * (q11EdgeS002G023082P06AtanDown ^ 2)) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4068196357480981617241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4068196357480981617241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P06AtanP0 * (q11EdgeS002G023082P06AtanDown ^ 2)) = q11EdgeS002G023082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P06AtanDown ^ 2) 0 q11EdgeS002G023082P06AtanP0 q11EdgeS002G023082P06AtanP1 q11EdgeS002G023082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_78e20df3158d0947 : q11EdgeS002G023082P06AtanP2 = N3.frac (16550221603021526775318952498197767828452081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G023082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P06AtanP2_exact : (q11EdgeS002G023082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G023082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G023082P06AtanP2 = N3.frac (16550221603021526775318952498197767828452081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_78e20df3158d0947
  have hBridge2 : q11EdgeS002G023082P06AtanP1 = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e704b3ac867ec8ab
  have hBridge3 : q11EdgeS002G023082P06AtanDown = N3.frac (-63782414171) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63782414171 : Int) * (-63782414171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4068196357480981617241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P06AtanDown ^ 2) = (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) := pow_two q11EdgeS002G023082P06AtanDown
  have hBridge10 : (q11EdgeS002G023082P06AtanDown ^ 2) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4068196357480981617241 : Int) * (4068196357480981617241 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (16550221603021526775318952498197767828452081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P06AtanP1 * (q11EdgeS002G023082P06AtanDown ^ 2)) = N3.frac (16550221603021526775318952498197767828452081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16550221603021526775318952498197767828452081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (16550221603021526775318952498197767828452081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P06AtanP1 * (q11EdgeS002G023082P06AtanDown ^ 2)) = q11EdgeS002G023082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P06AtanDown ^ 2) 1 q11EdgeS002G023082P06AtanP1 q11EdgeS002G023082P06AtanP2 q11EdgeS002G023082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_14427347f53f2606 : q11EdgeS002G023082P06AtanP3 = N3.frac (67329551240915227772248749506754101561421776381254039573051928521) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G023082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P06AtanP3_exact : (q11EdgeS002G023082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G023082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G023082P06AtanP3 = N3.frac (67329551240915227772248749506754101561421776381254039573051928521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_14427347f53f2606
  have hBridge2 : q11EdgeS002G023082P06AtanP2 = N3.frac (16550221603021526775318952498197767828452081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_78e20df3158d0947
  have hBridge3 : q11EdgeS002G023082P06AtanDown = N3.frac (-63782414171) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63782414171 : Int) * (-63782414171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4068196357480981617241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P06AtanDown ^ 2) = (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) := pow_two q11EdgeS002G023082P06AtanDown
  have hBridge10 : (q11EdgeS002G023082P06AtanDown ^ 2) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16550221603021526775318952498197767828452081 : Int) * (4068196357480981617241 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (67329551240915227772248749506754101561421776381254039573051928521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P06AtanP2 * (q11EdgeS002G023082P06AtanDown ^ 2)) = N3.frac (67329551240915227772248749506754101561421776381254039573051928521) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67329551240915227772248749506754101561421776381254039573051928521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (67329551240915227772248749506754101561421776381254039573051928521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P06AtanP2 * (q11EdgeS002G023082P06AtanDown ^ 2)) = q11EdgeS002G023082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P06AtanDown ^ 2) 2 q11EdgeS002G023082P06AtanP2 q11EdgeS002G023082P06AtanP3 q11EdgeS002G023082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_346da6ec8dea4ba8 : q11EdgeS002G023082P06AtanP4 = N3.frac (273909835109120435412853773104062664024082571236208936181794315530467327739104513230561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G023082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P06AtanP4_exact : (q11EdgeS002G023082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G023082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G023082P06AtanP4 = N3.frac (273909835109120435412853773104062664024082571236208936181794315530467327739104513230561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_346da6ec8dea4ba8
  have hBridge2 : q11EdgeS002G023082P06AtanP3 = N3.frac (67329551240915227772248749506754101561421776381254039573051928521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_14427347f53f2606
  have hBridge3 : q11EdgeS002G023082P06AtanDown = N3.frac (-63782414171) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63782414171 : Int) * (-63782414171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4068196357480981617241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P06AtanDown ^ 2) = (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) := pow_two q11EdgeS002G023082P06AtanDown
  have hBridge10 : (q11EdgeS002G023082P06AtanDown ^ 2) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67329551240915227772248749506754101561421776381254039573051928521 : Int) * (4068196357480981617241 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (273909835109120435412853773104062664024082571236208936181794315530467327739104513230561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P06AtanP3 * (q11EdgeS002G023082P06AtanDown ^ 2)) = N3.frac (273909835109120435412853773104062664024082571236208936181794315530467327739104513230561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (273909835109120435412853773104062664024082571236208936181794315530467327739104513230561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (273909835109120435412853773104062664024082571236208936181794315530467327739104513230561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P06AtanP3 * (q11EdgeS002G023082P06AtanDown ^ 2)) = q11EdgeS002G023082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P06AtanDown ^ 2) 3 q11EdgeS002G023082P06AtanP3 q11EdgeS002G023082P06AtanP4 q11EdgeS002G023082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_79848e883c22a83a : q11EdgeS002G023082P06AtanP5 = N3.frac (1114318993469140048289825899449568806989128605300048244750134486906851294680814845271292630157034311285702201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G023082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P06AtanP5_exact : (q11EdgeS002G023082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G023082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G023082P06AtanP5 = N3.frac (1114318993469140048289825899449568806989128605300048244750134486906851294680814845271292630157034311285702201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_79848e883c22a83a
  have hBridge2 : q11EdgeS002G023082P06AtanP4 = N3.frac (273909835109120435412853773104062664024082571236208936181794315530467327739104513230561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_346da6ec8dea4ba8
  have hBridge3 : q11EdgeS002G023082P06AtanDown = N3.frac (-63782414171) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63782414171 : Int) * (-63782414171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4068196357480981617241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P06AtanDown ^ 2) = (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) := pow_two q11EdgeS002G023082P06AtanDown
  have hBridge10 : (q11EdgeS002G023082P06AtanDown ^ 2) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (273909835109120435412853773104062664024082571236208936181794315530467327739104513230561 : Int) * (4068196357480981617241 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1114318993469140048289825899449568806989128605300048244750134486906851294680814845271292630157034311285702201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P06AtanP4 * (q11EdgeS002G023082P06AtanDown ^ 2)) = N3.frac (1114318993469140048289825899449568806989128605300048244750134486906851294680814845271292630157034311285702201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1114318993469140048289825899449568806989128605300048244750134486906851294680814845271292630157034311285702201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1114318993469140048289825899449568806989128605300048244750134486906851294680814845271292630157034311285702201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P06AtanP4 * (q11EdgeS002G023082P06AtanDown ^ 2)) = q11EdgeS002G023082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P06AtanDown ^ 2) 4 q11EdgeS002G023082P06AtanP4 q11EdgeS002G023082P06AtanP5 q11EdgeS002G023082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9c5fa211a2b281f7 : q11EdgeS002G023082P06AtanP6 = N3.frac (4533268470303029287976624101756945423217590187191885221699293463709759708825929506762864339860062833739992531129605419637293247441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G023082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P06AtanP6_exact : (q11EdgeS002G023082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G023082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G023082P06AtanP6 = N3.frac (4533268470303029287976624101756945423217590187191885221699293463709759708825929506762864339860062833739992531129605419637293247441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9c5fa211a2b281f7
  have hBridge2 : q11EdgeS002G023082P06AtanP5 = N3.frac (1114318993469140048289825899449568806989128605300048244750134486906851294680814845271292630157034311285702201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_79848e883c22a83a
  have hBridge3 : q11EdgeS002G023082P06AtanDown = N3.frac (-63782414171) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-63782414171 : Int) * (-63782414171 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4068196357480981617241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P06AtanDown ^ 2) = (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanDown) := pow_two q11EdgeS002G023082P06AtanDown
  have hBridge10 : (q11EdgeS002G023082P06AtanDown ^ 2) = N3.frac (4068196357480981617241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1114318993469140048289825899449568806989128605300048244750134486906851294680814845271292630157034311285702201 : Int) * (4068196357480981617241 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4533268470303029287976624101756945423217590187191885221699293463709759708825929506762864339860062833739992531129605419637293247441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P06AtanP5 * (q11EdgeS002G023082P06AtanDown ^ 2)) = N3.frac (4533268470303029287976624101756945423217590187191885221699293463709759708825929506762864339860062833739992531129605419637293247441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4533268470303029287976624101756945423217590187191885221699293463709759708825929506762864339860062833739992531129605419637293247441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4533268470303029287976624101756945423217590187191885221699293463709759708825929506762864339860062833739992531129605419637293247441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P06AtanP5 * (q11EdgeS002G023082P06AtanDown ^ 2)) = q11EdgeS002G023082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P06AtanDown ^ 2) 5 q11EdgeS002G023082P06AtanP5 q11EdgeS002G023082P06AtanP6 q11EdgeS002G023082P06AtanP5_exact hBridge19
def q11EdgeS002G023082P06AtanSeries : QI := ⟨((-311422607572389218345360829470792863715806517296783712438253454816129748234690925961570643208959486113267474763506375983865984503709893655860456987743684357 : Rat) / (6435 * 2 ^ 507)), ((-311422607569650763362638546816293407957875560687829955927432226902895310385110218663865285855330672727154071420983384721413423314384889356677752992213825787 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS002G023082P06AtanShifted : QI := ⟨((33292324589337968006269763416281976022888764979149354370450749410719547994337900891264658779014520157525246191453470037785179804115479363891012114456595573061863861352971 : Rat) / (613689422607421875 * 2 ^ 507)), ((33292324589599127425149723991988767331188390832489471848842094945445113052205323201698256756125766081601889864569867202585503850945597701308657391029136650780630196192757 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS002G023082P06AtanPositive : QI := ⟨((370609966468933533881577547001757718036582131173856903672359466275826809976964278720187310133171934662794678669153854449378593795882877734780624346879187570471548231055883 : Rat) / (613689422607421875 * 2 ^ 507)), ((370609966469194693301743168500426647585453954030315038762110314469627516753601536232873021207198712859861669207755920147581380966026036175771530917755486735610857111979509 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS002G023082P06AtanValue : QI := ⟨((1584748980949 : Rat) / 1099511627776), ((1584748980951 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2b0c7c429ee8b727 : q11EdgeS002G023082P06AtanSeries.lo = N3.frac (-311422607572389218345360829470792863715806517296783712438253454816129748234690925961570643208959486113267474763506375983865984503709893655860456987743684357) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eab4ac74f37d134c : q11EdgeS002G023082P06AtanSeries.hi = N3.frac (-311422607569650763362638546816293407957875560687829955927432226902895310385110218663865285855330672727154071420983384721413423314384889356677752992213825787) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P06AtanSeries_exact : atser q11EdgeS002G023082P06AtanRatio = q11EdgeS002G023082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G023082P06AtanRatio q11EdgeS002G023082P06AtanDown q11EdgeS002G023082P06AtanUp q11EdgeS002G023082P06AtanH0 q11EdgeS002G023082P06AtanP6 q11EdgeS002G023082P06AtanSeries
    q11EdgeS002G023082P06AtanDown_exact q11EdgeS002G023082P06AtanUp_exact q11EdgeS002G023082P06AtanH0_exact q11EdgeS002G023082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P06AtanDown = N3.frac (-63782414171) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G023082P06AtanUp = N3.frac (-127564828341) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G023082P06AtanH0 = N3.frac (1242699630961654958799789632499857270460204246353201452517151815171801092790684725623442980322254535056451498328888365051) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c0f6a829ff717b4f
  have hBridge7 : q11EdgeS002G023082P06AtanP6 = N3.frac (4533268470303029287976624101756945423217590187191885221699293463709759708825929506762864339860062833739992531129605419637293247441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9c5fa211a2b281f7
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-63782414171 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63782414170 rfl
  have hBridge11 : q11EdgeS002G023082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-63782414171 : Int) * (1242699630961654958799789632499857270460204246353201452517151815171801092790684725623442980322254535056451498328888365051 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (-79262382552145131601764123407777778522878311014152811396247767556572258820405855380397936357916641803453628331986672073705923537721 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanH0) = N3.frac (-79262382552145131601764123407777778522878311014152811396247767556572258820405855380397936357916641803453628331986672073705923537721) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G023082P06AtanDown) = N3.frac (63782414171) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-63782414171) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (63782414171 : Int) * (4533268470303029287976624101756945423217590187191885221699293463709759708825929506762864339860062833739992531129605419637293247441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (289142807121203427921668269024642341759507216772018242660718492120409051883223799944398758807241031843688116546955103355112094505663447886411 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G023082P06AtanDown) * q11EdgeS002G023082P06AtanP6) = N3.frac (289142807121203427921668269024642341759507216772018242660718492120409051883223799944398758807241031843688116546955103355112094505663447886411) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (289142807121203427921668269024642341759507216772018242660718492120409051883223799944398758807241031843688116546955103355112094505663447886411 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (289142807121203427921668269024642341759507216772018242660718492120409051883223799944398758807241031843688116546955103355112094505663447886411 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G023082P06AtanDown) * q11EdgeS002G023082P06AtanP6) / (13 : Rat)) = N3.frac (289142807121203427921668269024642341759507216772018242660718492120409051883223799944398758807241031843688116546955103355112094505663447886411) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-79262382552145131601764123407777778522878311014152811396247767556572258820405855380397936357916641803453628331986672073705923537721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (289142807121203427921668269024642341759507216772018242660718492120409051883223799944398758807241031843688116546955103355112094505663447886411 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-311422607572389218345360829470792863715806517296783712438253454816129748234690925961570643208959486113267474763506375983865984503709893655860456987743684357 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanH0) - (((-q11EdgeS002G023082P06AtanDown) * q11EdgeS002G023082P06AtanP6) / (13 : Rat))) = N3.frac (-311422607572389218345360829470792863715806517296783712438253454816129748234690925961570643208959486113267474763506375983865984503709893655860456987743684357) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-79262382552145131601764123407777778522878311014152811396247767556572258820405855380397936357916641803453628331986672073705923537721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (289142807121203427921668269024642341759507216772018242660718492120409051883223799944398758807241031843688116546955103355112094505663447886411 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-311422607572102966966310838077150412129472121378441800293649156755895636927491721000206251647014531342048306141981124748484498951388332682299850174336137467 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanH0) + (((-q11EdgeS002G023082P06AtanDown) * q11EdgeS002G023082P06AtanP6) / (13 : Rat))) = N3.frac (-311422607572102966966310838077150412129472121378441800293649156755895636927491721000206251647014531342048306141981124748484498951388332682299850174336137467) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-127564828341 : Int) * 549755813888 - (-63782414171 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G023082P06AtanUp - q11EdgeS002G023082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-311422607572102966966310838077150412129472121378441800293649156755895636927491721000206251647014531342048306141981124748484498951388332682299850174336137467 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-311422607569650763362638546816293407957875560687829955927432226902895310385110218663865285855330672727154071420983384721413423314384889356677752992213825787 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanH0) + (((-q11EdgeS002G023082P06AtanDown) * q11EdgeS002G023082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G023082P06AtanUp - q11EdgeS002G023082P06AtanDown)) = N3.frac (-311422607569650763362638546816293407957875560687829955927432226902895310385110218663865285855330672727154071420983384721413423314384889356677752992213825787) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G023082P06AtanSeries.lo = N3.frac (-311422607572389218345360829470792863715806517296783712438253454816129748234690925961570643208959486113267474763506375983865984503709893655860456987743684357) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b0c7c429ee8b727
  have hBridge53 : q11EdgeS002G023082P06AtanSeries.hi = N3.frac (-311422607569650763362638546816293407957875560687829955927432226902895310385110218663865285855330672727154071420983384721413423314384889356677752992213825787) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eab4ac74f37d134c
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-311422607572389218345360829470792863715806517296783712438253454816129748234690925961570643208959486113267474763506375983865984503709893655860456987743684357 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-311422607572389218345360829470792863715806517296783712438253454816129748234690925961570643208959486113267474763506375983865984503709893655860456987743684357 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanH0) - (((-q11EdgeS002G023082P06AtanDown) * q11EdgeS002G023082P06AtanP6) / (13 : Rat))) = q11EdgeS002G023082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-311422607569650763362638546816293407957875560687829955927432226902895310385110218663865285855330672727154071420983384721413423314384889356677752992213825787 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-311422607569650763362638546816293407957875560687829955927432226902895310385110218663865285855330672727154071420983384721413423314384889356677752992213825787 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G023082P06AtanDown * q11EdgeS002G023082P06AtanH0) + (((-q11EdgeS002G023082P06AtanDown) * q11EdgeS002G023082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G023082P06AtanUp - q11EdgeS002G023082P06AtanDown)) = q11EdgeS002G023082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_155e4015733b4e03 : q11EdgeS002G023082P06AtanShifted.lo = N3.frac (33292324589337968006269763416281976022888764979149354370450749410719547994337900891264658779014520157525246191453470037785179804115479363891012114456595573061863861352971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_506b03a8218b50a1 : q11EdgeS002G023082P06AtanShifted.hi = N3.frac (33292324589599127425149723991988767331188390832489471848842094945445113052205323201698256756125766081601889864569867202585503850945597701308657391029136650780630196192757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P06AtanShifted_exact : atanS q11EdgeS002G023082P06AtanReduced = q11EdgeS002G023082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G023082P06AtanReduced q11EdgeS002G023082P06AtanRatio q11EdgeS002G023082P06AtanIndex q11EdgeS002G023082P06AtanSeries q11EdgeS002G023082P06AtanShifted
    q11EdgeS002G023082P06AtanIndex_exact q11EdgeS002G023082P06AtanRatio_exact q11EdgeS002G023082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G023082P06AtanSeries.lo = N3.frac (-311422607572389218345360829470792863715806517296783712438253454816129748234690925961570643208959486113267474763506375983865984503709893655860456987743684357) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b0c7c429ee8b727
  have hBridge9 : q11EdgeS002G023082P06AtanSeries.hi = N3.frac (-311422607569650763362638546816293407957875560687829955927432226902895310385110218663865285855330672727154071420983384721413423314384889356677752992213825787) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eab4ac74f37d134c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-311422607572389218345360829470792863715806517296783712438253454816129748234690925961570643208959486113267474763506375983865984503709893655860456987743684357 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (33292324589337968006269763416281976022888764979149354370450749410719547994337900891264658779014520157525246191453470037785179804115479363891012114456595573061863861352971 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G023082P06AtanSeries.lo) = N3.frac (33292324589337968006269763416281976022888764979149354370450749410719547994337900891264658779014520157525246191453470037785179804115479363891012114456595573061863861352971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-311422607569650763362638546816293407957875560687829955927432226902895310385110218663865285855330672727154071420983384721413423314384889356677752992213825787 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (33292324589599127425149723991988767331188390832489471848842094945445113052205323201698256756125766081601889864569867202585503850945597701308657391029136650780630196192757 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G023082P06AtanSeries.hi) = N3.frac (33292324589599127425149723991988767331188390832489471848842094945445113052205323201698256756125766081601889864569867202585503850945597701308657391029136650780630196192757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G023082P06AtanShifted.lo = N3.frac (33292324589337968006269763416281976022888764979149354370450749410719547994337900891264658779014520157525246191453470037785179804115479363891012114456595573061863861352971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_155e4015733b4e03
  have hBridge21 : q11EdgeS002G023082P06AtanShifted.hi = N3.frac (33292324589599127425149723991988767331188390832489471848842094945445113052205323201698256756125766081601889864569867202585503850945597701308657391029136650780630196192757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_506b03a8218b50a1
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (33292324589337968006269763416281976022888764979149354370450749410719547994337900891264658779014520157525246191453470037785179804115479363891012114456595573061863861352971 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (33292324589337968006269763416281976022888764979149354370450749410719547994337900891264658779014520157525246191453470037785179804115479363891012114456595573061863861352971 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G023082P06AtanSeries.lo) = q11EdgeS002G023082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (33292324589599127425149723991988767331188390832489471848842094945445113052205323201698256756125766081601889864569867202585503850945597701308657391029136650780630196192757 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (33292324589599127425149723991988767331188390832489471848842094945445113052205323201698256756125766081601889864569867202585503850945597701308657391029136650780630196192757 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G023082P06AtanSeries.hi) = q11EdgeS002G023082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G023082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2c5e9ceb590c5d18 : q11EdgeS002G023082P06AtanPositive.lo = N3.frac (370609966468933533881577547001757718036582131173856903672359466275826809976964278720187310133171934662794678669153854449378593795882877734780624346879187570471548231055883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24d6c0163e3ec570 : q11EdgeS002G023082P06AtanPositive.hi = N3.frac (370609966469194693301743168500426647585453954030315038762110314469627516753601536232873021207198712859861669207755920147581380966026036175771530917755486735610857111979509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P06AtanPositive_exact : atanP q11EdgeS002G023082P06AtanMagnitude = q11EdgeS002G023082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G023082P06AtanMagnitude q11EdgeS002G023082P06AtanReduced q11EdgeS002G023082P06AtanShifted q11EdgeS002G023082P06AtanPositive
    q11EdgeS002G023082P06AtanReduced_exact q11EdgeS002G023082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P06AtanMagnitude = N3.frac (2331868628715214884403) (303618424850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (303618424850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303618424849999999999 rfl
  have hInt7 : (1 : Int) * 303618424850000000000 < (2331868628715214884403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2028250203865214884402 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G023082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G023082P06AtanShifted.lo = N3.frac (33292324589337968006269763416281976022888764979149354370450749410719547994337900891264658779014520157525246191453470037785179804115479363891012114456595573061863861352971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_155e4015733b4e03
  have hBridge24 : q11EdgeS002G023082P06AtanShifted.hi = N3.frac (33292324589599127425149723991988767331188390832489471848842094945445113052205323201698256756125766081601889864569867202585503850945597701308657391029136650780630196192757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_506b03a8218b50a1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (33292324589599127425149723991988767331188390832489471848842094945445113052205323201698256756125766081601889864569867202585503850945597701308657391029136650780630196192757 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (370609966468933533881577547001757718036582131173856903672359466275826809976964278720187310133171934662794678669153854449378593795882877734780624346879187570471548231055883 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082P06AtanShifted.hi) = N3.frac (370609966468933533881577547001757718036582131173856903672359466275826809976964278720187310133171934662794678669153854449378593795882877734780624346879187570471548231055883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (33292324589337968006269763416281976022888764979149354370450749410719547994337900891264658779014520157525246191453470037785179804115479363891012114456595573061863861352971 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (370609966469194693301743168500426647585453954030315038762110314469627516753601536232873021207198712859861669207755920147581380966026036175771530917755486735610857111979509 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082P06AtanShifted.lo) = N3.frac (370609966469194693301743168500426647585453954030315038762110314469627516753601536232873021207198712859861669207755920147581380966026036175771530917755486735610857111979509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G023082P06AtanPositive.lo = N3.frac (370609966468933533881577547001757718036582131173856903672359466275826809976964278720187310133171934662794678669153854449378593795882877734780624346879187570471548231055883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c5e9ceb590c5d18
  have hBridge46 : q11EdgeS002G023082P06AtanPositive.hi = N3.frac (370609966469194693301743168500426647585453954030315038762110314469627516753601536232873021207198712859861669207755920147581380966026036175771530917755486735610857111979509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_24d6c0163e3ec570
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (370609966468933533881577547001757718036582131173856903672359466275826809976964278720187310133171934662794678669153854449378593795882877734780624346879187570471548231055883 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (370609966468933533881577547001757718036582131173856903672359466275826809976964278720187310133171934662794678669153854449378593795882877734780624346879187570471548231055883 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082P06AtanShifted.hi) = q11EdgeS002G023082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (370609966469194693301743168500426647585453954030315038762110314469627516753601536232873021207198712859861669207755920147581380966026036175771530917755486735610857111979509 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (370609966469194693301743168500426647585453954030315038762110314469627516753601536232873021207198712859861669207755920147581380966026036175771530917755486735610857111979509 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082P06AtanShifted.lo) = q11EdgeS002G023082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G023082P06AtanValue_exact : atanI q11EdgeS002G023082P06AtanArgument = q11EdgeS002G023082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G023082P06AtanArgument q11EdgeS002G023082P06AtanMagnitude q11EdgeS002G023082P06AtanPositive q11EdgeS002G023082P06AtanValue
    q11EdgeS002G023082P06AtanMagnitude_exact q11EdgeS002G023082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P06AtanArgument = N3.frac (2331868628715214884403) (303618424850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (303618424850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303618424849999999999 rfl
  have hInt7 : (0 : Int) * 303618424850000000000 ≤ (2331868628715214884403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2331868628715214884403 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G023082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082P06AtanPositive.lo = N3.frac (370609966468933533881577547001757718036582131173856903672359466275826809976964278720187310133171934662794678669153854449378593795882877734780624346879187570471548231055883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c5e9ceb590c5d18
  have hBridge10 : q11EdgeS002G023082P06AtanPositive.hi = N3.frac (370609966469194693301743168500426647585453954030315038762110314469627516753601536232873021207198712859861669207755920147581380966026036175771530917755486735610857111979509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_24d6c0163e3ec570
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1584748980949 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (370609966468933533881577547001757718036582131173856903672359466275826809976964278720187310133171934662794678669153854449378593795882877734780624346879187570471548231055883 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 226014521514774852005739854972260671125236685240652413596204414276182208364132997652895560458734337413814094041787913723996085071420702890050247872766707423147272551006208 rfl
  have hInt13 : (370609966468933533881577547001757718036582131173856903672359466275826809976964278720187310133171934662794678669153854449378593795882877734780624346879187570471548231055883 : Int) * 1099511627776 < ((1584748980949 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31117663077652796108699545651342851146663846574375930157762626174240411018973456945173812638399369266678530620820106990656173789330914594058261344001292576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS002G023082P06AtanPositive.lo) = N3.frac (1584748980949) 1099511627776 := root129_rdn_cert (1584748980949 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1584748980951 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (370609966469194693301743168500426647585453954030315038762110314469627516753601536232873021207198712859861669207755920147581380966026036175771530917755486735610857111979509 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 256030156097686017407475799944180442137942259954883021684721993945464644242577695554038317831633906749269688726220372193536630614455211564075748457070048891136250147241983 rfl
  have hInt17 : (370609966469194693301743168500426647585453954030315038762110314469627516753601536232873021207198712859861669207755920147581380966026036175771530917755486735610857111979509 : Int) * 1099511627776 ≤ (1584748980951 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1102028494741630706963600679423080133958271860145322069245046504957975140528759044031055265499799931222935936387648521115628246296405920032760759697951108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS002G023082P06AtanPositive.hi) = N3.frac (1584748980951) 1099511627776 := root129_rup_cert (1584748980951 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G023082P06AtanValue.lo = N3.frac (1584748980949) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G023082P06AtanValue.hi = N3.frac (1584748980951) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1584748980949 : Int) * 1099511627776 = (1584748980949 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G023082P06AtanPositive.lo) = q11EdgeS002G023082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1584748980951 : Int) * 1099511627776 = (1584748980951 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G023082P06AtanPositive.hi) = q11EdgeS002G023082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G023082P06 : EV := ⟨⟨((-725193180075 : Rat) / 1099511627776), ((-725193180073 : Rat) / 1099511627776)⟩, ⟨((743141037607 : Rat) / 2199023255552), ((743141037609 : Rat) / 2199023255552)⟩, ⟨((1584748980949 : Rat) / 1099511627776), ((1584748980951 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G023082P06AtU_exact : edge q11EdgeS002G023082P06U q11EdgeS002G023082Y = q11EdgeS002G023082P06 := by
  refine q11Edge082_exact q11EdgeS002G023082P06U q11EdgeS002G023082Y q11EdgeS002G023082P06LogArgument q11EdgeS002G023082P06AtanArgument q11EdgeS002G023082P06LogValue q11EdgeS002G023082P06AtanValue q11EdgeS002G023082P06
    q11EdgeS002G023082P06LogArgument_exact q11EdgeS002G023082P06AtanArgument_exact q11EdgeS002G023082P06LogValue_exact q11EdgeS002G023082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P06U = N3.frac (6995605886145644653209) (5031641552646805205000) := rfl
  have hBridge5 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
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
  have hInt17 : 0 < (5031641552646805205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5031641552646805204999 rfl
  have hInt18 : (0 : Int) * 5031641552646805205000 ≤ (6995605886145644653209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6995605886145644653209 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G023082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006328310529361041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006328310529361040 rfl
  have hInt22 : (0 : Int) * 1006328310529361041 ≤ (182171054910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182171054910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G023082P06LogValue.lo = N3.frac (743141037607) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G023082P06LogValue.hi = N3.frac (743141037609) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (743141037607 : Int) * (2199023255552 : Int) = (743141037607 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P06LogValue.lo) = N3.frac (743141037607) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (743141037609 : Int) * (2199023255552 : Int) = (743141037609 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P06LogValue.hi) = N3.frac (743141037609) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G023082P06AtanValue.lo = N3.frac (1584748980949) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G023082P06AtanValue.hi = N3.frac (1584748980951) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((743141037607 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1455882217945 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1455882217945) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2212939357574419516862215749632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6995605886145644653209 : Int) * (-1455882217945 : Int) * (2212939357574419516862215749632000 : Int) = (-2036955642678163657003149856327101 : Int) * 5031641552646805205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2036955642678163657003149856327101) (2212939357574419516862215749632000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (182171054910000000 : Int) * (1584748980949 : Int) * (8644294365525076237743030272 : Int) = (2255432762711147053981171875 : Int) * 1006328310529361041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G023082Y * q11EdgeS002G023082P06AtanValue.lo) = N3.frac (2255432762711147053981171875) (8644294365525076237743030272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2212939357574419516862215749632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2212939357574419516862215749632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2036955642678163657003149856327101 : Int) * 8644294365525076237743030272 + (2255432762711147053981171875 : Int) * 2212939357574419516862215749632000) * (2212939357574419516862215749632000 : Int) = (-1459564855424110011183969856327101 : Int) * 2212939357574419516862215749632000 * 8644294365525076237743030272 := rfl
  have hBridge57 : ((q11EdgeS002G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P06AtanValue.lo)) = N3.frac (-1459564855424110011183969856327101) (2212939357574419516862215749632000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((743141037609 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1455882217943 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1455882217943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11064696787872097584311078748160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6995605886145644653209 : Int) * (-1455882217943 : Int) * (11064696787872097584311078748160000 : Int) = (-10184778213376827073243457992329087 : Int) * 5031641552646805205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10184778213376827073243457992329087) (11064696787872097584311078748160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (182171054910000000 : Int) * (1584748980951 : Int) * (8644294365525076237743030272 : Int) = (2255432762713993476714140625 : Int) * 1006328310529361041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G023082Y * q11EdgeS002G023082P06AtanValue.hi) = N3.frac (2255432762713993476714140625) (8644294365525076237743030272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11064696787872097584311078748160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11064696787872097584311078748160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10184778213376827073243457992329087 : Int) * 8644294365525076237743030272 + (2255432762713993476714140625 : Int) * 11064696787872097584311078748160000) * (11064696787872097584311078748160000 : Int) = (-7297824277102915423049357992329087 : Int) * 11064696787872097584311078748160000 * 8644294365525076237743030272 := rfl
  have hBridge77 : ((q11EdgeS002G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P06AtanValue.hi)) = N3.frac (-7297824277102915423049357992329087) (11064696787872097584311078748160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2212939357574419516862215749632000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-725193180075 : Int) * 2212939357574419516862215749632000 ≤ (-1459564855424110011183969856327101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 515526672471063358452417769242624 rfl
  have hInt80 : (-1459564855424110011183969856327101 : Int) * 1099511627776 < ((-725193180075 : Int)+1) * 2212939357574419516862215749632000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1697412685103356158409797980389375 rfl
  have hBridge81 : (rdn ((q11EdgeS002G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P06AtanValue.lo))) = N3.frac (-725193180075) 1099511627776 := root129_rdn_cert (-725193180075 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11064696787872097584311078748160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-725193180073 : Int)-1) * 11064696787872097584311078748160000 < (-7297824277102915423049357992329087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10902420467149252110079607321919487 rfl
  have hInt84 : (-7297824277102915423049357992329087 : Int) * 1099511627776 ≤ (-725193180073 : Int) * 11064696787872097584311078748160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162276320722845474231471426240512 rfl
  have hBridge85 : (rup ((q11EdgeS002G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P06AtanValue.hi))) = N3.frac (-725193180073) 1099511627776 := root129_rup_cert (-725193180073 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G023082P06.g.lo = N3.frac (-725193180075) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-725193180075 : Int) * 1099511627776 = (-725193180075 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P06AtanValue.lo))) = q11EdgeS002G023082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G023082P06.g.hi = N3.frac (-725193180073) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-725193180073 : Int) * 1099511627776 = (-725193180073 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P06AtanValue.hi))) = q11EdgeS002G023082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G023082P06.l.lo = N3.frac (743141037607) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (743141037607 : Int) * 2199023255552 = (743141037607 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P06LogValue.lo) = q11EdgeS002G023082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G023082P06.l.hi = N3.frac (743141037609) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (743141037609 : Int) * 2199023255552 = (743141037609 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P06LogValue.hi) = q11EdgeS002G023082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G023082P06.a.lo = N3.frac (1584748980949) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1584748980949 : Int) * 1099511627776 = (1584748980949 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G023082P06AtanValue.lo = q11EdgeS002G023082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G023082P06.a.hi = N3.frac (1584748980951) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1584748980951 : Int) * 1099511627776 = (1584748980951 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G023082P06AtanValue.hi = q11EdgeS002G023082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G023082P06_exact : edge (q11EdgeS002G023082X - pinnedEdge 6) q11EdgeS002G023082Y = q11EdgeS002G023082P06 := by
  rw [q11EdgeS002G023082P06U_exact]
  exact q11EdgeS002G023082P06AtU_exact

end Li2Lean.P0.Q11Data
end
