/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G021.Coordinates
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
def q11EdgeS003G021082F03U : Rat := ((29862658030253962379421 : Rat) / 5098709782749406645000)
def q11EdgeS003G021082F03LogArgument : Rat := ((894366564490472281213555861691421175964295241 : Rat) / 25996841448704501507676213099570156025000000)
def q11EdgeS003G021082F03AtanArgument : Rat := ((29862658030253962379421 : Rat) / 1608794535850000000000)
theorem q11EdgeS003G021082F03U_exact : q11EdgeS003G021082X + frequencyEdge 3 = q11EdgeS003G021082F03U := by
  have hBridge1 : q11EdgeS003G021082X = N3.frac (12017173790631039121921) (5098709782749406645000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12017173790631039121921 : Int) * 2 + (7 : Int) * 5098709782749406645000) * (5098709782749406645000 : Int) = (29862658030253962379421 : Int) * 5098709782749406645000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G021082X + frequencyEdge 3) = N3.frac (29862658030253962379421) (5098709782749406645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G021082F03U = N3.frac (29862658030253962379421) (5098709782749406645000) := rfl
  have hInt9 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29862658030253962379421 : Int) * 5098709782749406645000 = (29862658030253962379421 : Int) * 5098709782749406645000 := rfl
  have hBridge12 : (q11EdgeS003G021082X + frequencyEdge 3) = q11EdgeS003G021082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G021082F03LogArgument_exact : q11EdgeS003G021082F03U ^ 2 + q11EdgeS003G021082Y ^ 2 = q11EdgeS003G021082F03LogArgument := by
  have hBridge1 : q11EdgeS003G021082F03U = N3.frac (29862658030253962379421) (5098709782749406645000) := rfl
  have hInt2 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29862658030253962379421 : Int) * (29862658030253962379421 : Int) * (25996841448704501507676213099570156025000000 : Int) = (891778344631891464278333361691421175964295241 : Int) * 5098709782749406645000 * 5098709782749406645000 := rfl
  have hBridge6 : (q11EdgeS003G021082F03U * q11EdgeS003G021082F03U) = N3.frac (891778344631891464278333361691421175964295241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F03U ^ 2) = (q11EdgeS003G021082F03U * q11EdgeS003G021082F03U) := pow_two q11EdgeS003G021082F03U
  have hBridge8 : (q11EdgeS003G021082F03U ^ 2) = N3.frac (891778344631891464278333361691421175964295241) (25996841448704501507676213099570156025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt10 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1039873657948180060307048523982806241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (321758907170000000 : Int) * (321758907170000000 : Int) * (1039873657948180060307048523982806241 : Int) = (103528794343232677408900000000000000 : Int) * 1019741956549881329 * 1019741956549881329 := rfl
  have hBridge14 : (q11EdgeS003G021082Y * q11EdgeS003G021082Y) = N3.frac (103528794343232677408900000000000000) (1039873657948180060307048523982806241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G021082Y ^ 2) = (q11EdgeS003G021082Y * q11EdgeS003G021082Y) := pow_two q11EdgeS003G021082Y
  have hBridge16 : (q11EdgeS003G021082Y ^ 2) = N3.frac (103528794343232677408900000000000000) (1039873657948180060307048523982806241) := hBridge15.trans hBridge14
  have hInt17 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1039873657948180060307048523982806241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((891778344631891464278333361691421175964295241 : Int) * 1039873657948180060307048523982806241 + (103528794343232677408900000000000000 : Int) * 25996841448704501507676213099570156025000000) * (25996841448704501507676213099570156025000000 : Int) = (894366564490472281213555861691421175964295241 : Int) * 25996841448704501507676213099570156025000000 * 1039873657948180060307048523982806241 := rfl
  have hBridge21 : ((q11EdgeS003G021082F03U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = N3.frac (894366564490472281213555861691421175964295241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G021082F03LogArgument = N3.frac (894366564490472281213555861691421175964295241) (25996841448704501507676213099570156025000000) := rfl
  have hInt23 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (894366564490472281213555861691421175964295241 : Int) * 25996841448704501507676213099570156025000000 = (894366564490472281213555861691421175964295241 : Int) * 25996841448704501507676213099570156025000000 := rfl
  have hBridge26 : ((q11EdgeS003G021082F03U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = q11EdgeS003G021082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G021082F03AtanArgument_exact : q11EdgeS003G021082F03U / q11EdgeS003G021082Y = q11EdgeS003G021082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G021082F03U = N3.frac (29862658030253962379421) (5098709782749406645000) := rfl
  have hBridge2 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (321758907170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29862658030253962379421 : Int) * 1019741956549881329 * (1608794535850000000000 : Int) = (29862658030253962379421 : Int) * 5098709782749406645000 * (321758907170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G021082F03U / q11EdgeS003G021082Y) = N3.frac (29862658030253962379421) (1608794535850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G021082F03AtanArgument = N3.frac (29862658030253962379421) (1608794535850000000000) := rfl
  have hInt10 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29862658030253962379421 : Int) * 1608794535850000000000 = (29862658030253962379421 : Int) * 1608794535850000000000 := rfl
  have hBridge13 : (q11EdgeS003G021082F03U / q11EdgeS003G021082Y) = q11EdgeS003G021082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G021082F03LogK : Int := 5
def q11EdgeS003G021082F03LogDown : Rat := ((1182074415525 : Rat) / 1099511627776)
def q11EdgeS003G021082F03LogUp : Rat := ((591037207763 : Rat) / 549755813888)
def q11EdgeS003G021082F03LogY : Rat := ((82562787749 : Rat) / 2281586043301)
theorem q11EdgeS003G021082F03LogK_exact : logRed q11EdgeS003G021082F03LogArgument = q11EdgeS003G021082F03LogK := by
  have hBridge1 : q11EdgeS003G021082F03LogArgument = N3.frac (894366564490472281213555861691421175964295241) (25996841448704501507676213099570156025000000) := rfl
  have hInt2 : (25996841448704501507676213099570156025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10273174894655805443059781347372081943898361 : Int) * 894366564490472281213555861691421175964295241 + (-353426940540922761648296806008142713151342140 : Int) * 25996841448704501507676213099570156025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G021082F03LogArgument.num = (894366564490472281213555861691421175964295241 : Int) ∧ q11EdgeS003G021082F03LogArgument.den = (25996841448704501507676213099570156025000000 : Nat) := N3.canonical hInt2 (10273174894655805443059781347372081943898361) (-353426940540922761648296806008142713151342140) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 894366564490472281213555861691421175964295241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (894366564490472281213555861691421175964295241 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 894366564490472281213555861691421175964295241 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25996841448704501507676213099570156025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25996841448704501507676213099570156025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25996841448704501507676213099570156025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (831898926358544048245638819186244992800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (894366564490472281213555861691421175964295241 : Int) * 1 * (831898926358544048245638819186244992800000000 : Int) = (894366564490472281213555861691421175964295241 : Int) * 25996841448704501507676213099570156025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G021082F03LogArgument / pow2z (5 : Int)) = N3.frac (894366564490472281213555861691421175964295241) (831898926358544048245638819186244992800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (831898926358544048245638819186244992800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 831898926358544048245638819186244992799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (894366564490472281213555861691421175964295241 : Int) * 3 ≤ (4 : Int) * 831898926358544048245638819186244992800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 644496011962759349341887691670716443307114277 rfl
  have hBridge42 : (q11EdgeS003G021082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (831898926358544048245638819186244992800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 831898926358544048245638819186244992799999999 rfl
  have hInt45 : (2 : Int) * 831898926358544048245638819186244992800000000 ≤ (894366564490472281213555861691421175964295241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1019301840754328747149389946701773542292885723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G021082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G021082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G021082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 894366564490472281213555861691421175964295241 : Int) - (Nat.log2 25996841448704501507676213099570156025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G021082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G021082F03LogDown_exact : rdn (q11EdgeS003G021082F03LogArgument / pow2z q11EdgeS003G021082F03LogK) = q11EdgeS003G021082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G021082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G021082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F03LogArgument = N3.frac (894366564490472281213555861691421175964295241) (25996841448704501507676213099570156025000000) := rfl
  have hInt10 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (831898926358544048245638819186244992800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (894366564490472281213555861691421175964295241 : Int) * 1 * (831898926358544048245638819186244992800000000 : Int) = (894366564490472281213555861691421175964295241 : Int) * 25996841448704501507676213099570156025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F03LogArgument / pow2z q11EdgeS003G021082F03LogK) = N3.frac (894366564490472281213555861691421175964295241) (831898926358544048245638819186244992800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (831898926358544048245638819186244992800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1182074415525 : Int) * 831898926358544048245638819186244992800000000 ≤ (894366564490472281213555861691421175964295241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197085540193921345609111815780553668560214016 rfl
  have hInt18 : (894366564490472281213555861691421175964295241 : Int) * 1099511627776 < ((1182074415525 : Int)+1) * 831898926358544048245638819186244992800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 634813386164622702636527003405691324239785983 rfl
  have hBridge19 : (rdn (q11EdgeS003G021082F03LogArgument / pow2z q11EdgeS003G021082F03LogK)) = N3.frac (1182074415525) 1099511627776 := root129_rdn_cert (1182074415525 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082F03LogDown = N3.frac (1182074415525) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1182074415525 : Int) * 1099511627776 = (1182074415525 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G021082F03LogArgument / pow2z q11EdgeS003G021082F03LogK)) = q11EdgeS003G021082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082F03LogUp_exact : rup (q11EdgeS003G021082F03LogArgument / pow2z q11EdgeS003G021082F03LogK) = q11EdgeS003G021082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G021082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G021082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F03LogArgument = N3.frac (894366564490472281213555861691421175964295241) (25996841448704501507676213099570156025000000) := rfl
  have hInt10 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (831898926358544048245638819186244992800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (894366564490472281213555861691421175964295241 : Int) * 1 * (831898926358544048245638819186244992800000000 : Int) = (894366564490472281213555861691421175964295241 : Int) * 25996841448704501507676213099570156025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F03LogArgument / pow2z q11EdgeS003G021082F03LogK) = N3.frac (894366564490472281213555861691421175964295241) (831898926358544048245638819186244992800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (831898926358544048245638819186244992800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1182074415526 : Int)-1) * 831898926358544048245638819186244992800000000 < (894366564490472281213555861691421175964295241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197085540193921345609111815780553668560214015 rfl
  have hInt18 : (894366564490472281213555861691421175964295241 : Int) * 1099511627776 ≤ (1182074415526 : Int) * 831898926358544048245638819186244992800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 634813386164622702636527003405691324239785984 rfl
  have hBridge19 : (rup (q11EdgeS003G021082F03LogArgument / pow2z q11EdgeS003G021082F03LogK)) = N3.frac (1182074415526) 1099511627776 := root129_rup_cert (1182074415526 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082F03LogUp = N3.frac (591037207763) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1182074415526 : Int) * 549755813888 = (591037207763 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G021082F03LogArgument / pow2z q11EdgeS003G021082F03LogK)) = q11EdgeS003G021082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082F03LogY_exact : logCoordinate q11EdgeS003G021082F03LogDown = q11EdgeS003G021082F03LogY := by
  have hBridge1 : q11EdgeS003G021082F03LogDown = N3.frac (1182074415525) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1182074415525 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (82562787749 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G021082F03LogDown - (1 : Rat)) = N3.frac (82562787749) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1182074415525 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2281586043301 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G021082F03LogDown + (1 : Rat)) = N3.frac (2281586043301) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82562787749 : Int) * 1099511627776 * (2281586043301 : Int) = (82562787749 : Int) * 1099511627776 * (2281586043301 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G021082F03LogDown - (1 : Rat)) / (q11EdgeS003G021082F03LogDown + (1 : Rat))) = N3.frac (82562787749) (2281586043301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G021082F03LogDown = ((q11EdgeS003G021082F03LogDown - (1 : Rat)) / (q11EdgeS003G021082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G021082F03LogDown = N3.frac (82562787749) (2281586043301) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G021082F03LogY = N3.frac (82562787749) (2281586043301) := rfl
  have hInt23 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82562787749 : Int) * 2281586043301 = (82562787749 : Int) * 2281586043301 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G021082F03LogDown = q11EdgeS003G021082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G021082F03LogH0 : Rat := ((13251389733809573800681307643523229957873427936684583326794938123920651238087574411249561409630552578530947269295886041624176908 : Rat) / 13245603621009069538687255857357649876404449613796002571162168637417571795230421160880908829861619894629923881047028838223598465)
def q11EdgeS003G021082F03LogH1 : Rat := ((848825071752316972246852962052898439311039207232865283299174462499649620969761265464513068250733837443 : Rat) / 2544474198477829823194390464603970233648018918625406056387591938966780005280638112451134781761428079465)
def q11EdgeS003G021082F03LogH2 : Rat := ((97849988393303033014503835404427476529576499346431962866230483671894882888288 : Rat) / 488792291538176733118793390265791556304760934131370810776663822508902847960465)
def q11EdgeS003G021082F03LogH3 : Rat := ((2685500065868008721081165311687666721979537868266239 : Rat) / 18779353660577011815389858730606886445179745368648293)
def q11EdgeS003G021082F03LogH4 : Rat := ((57323333128133016937125620 : Rat) / 515357852425605352050683499)
def q11EdgeS003G021082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082F03LogP1 : Rat := ((6816613920886424487001 : Rat) / 5205634872985912646976601)
def q11EdgeS003G021082F03LogP2 : Rat := ((46466225346422593395025499678994986017974001 : Rat) / 27098634430847058896666462814728551868946241513201)
def q11EdgeS003G021082F03LogP3 : Rat := ((316742318547469872304606390727534242798593766070927691601780461001 : Rat) / 141065596403514208692292464723172166321720327310640926631071810247879609801)
def q11EdgeS003G021082F03LogP4 : Rat := ((2159110097944525459562150712178382544247434726562713867539782465651707115041036711948001 : Rat) / 734335988016689703663604751689457498888317148232440420313879347465160174684166843420240918257266401)
def q11EdgeS003G021082F03LogP5 : Rat := ((14717819950375103696394908494821839189321049031365254613552303657221648930226221604485926591225634593812435001 : Rat) / 3822685027708245177110319150752568506898831057372583714621116489875201095304594851625081913379976881567077599147771670483001)
def q11EdgeS003G021082F03LogP6 : Rat := ((100325696358826877077573321634527832553558164044492139808203967537357849894767647240070600574481791231966718069572680624576081922001 : Rat) / 19899502488679160850116950901533468999115580029172359420058067394668318224019983128233654829146515587118495589667102593738399551865920575096015259601)
theorem q11EdgeS003G021082F03LogH6_exact : hsum (q11EdgeS003G021082F03LogY ^ 2) 6 0 = q11EdgeS003G021082F03LogH6 := by
  have hBridge1 : q11EdgeS003G021082F03LogY = N3.frac (82562787749) (2281586043301) := rfl
  have hInt2 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82562787749 : Int) * (82562787749 : Int) * (5205634872985912646976601 : Int) = (6816613920886424487001 : Int) * 2281586043301 * 2281586043301 := rfl
  have hBridge6 : (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) = N3.frac (6816613920886424487001) (5205634872985912646976601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F03LogY ^ 2) = (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) := pow_two q11EdgeS003G021082F03LogY
  have hBridge8 : (q11EdgeS003G021082F03LogY ^ 2) = N3.frac (6816613920886424487001) (5205634872985912646976601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G021082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G021082F03LogH5_exact : hsum (q11EdgeS003G021082F03LogY ^ 2) 5 1 = q11EdgeS003G021082F03LogH5 := by
  have hBridge1 : q11EdgeS003G021082F03LogY = N3.frac (82562787749) (2281586043301) := rfl
  have hInt2 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82562787749 : Int) * (82562787749 : Int) * (5205634872985912646976601 : Int) = (6816613920886424487001 : Int) * 2281586043301 * 2281586043301 := rfl
  have hBridge6 : (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) = N3.frac (6816613920886424487001) (5205634872985912646976601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F03LogY ^ 2) = (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) := pow_two q11EdgeS003G021082F03LogY
  have hBridge8 : (q11EdgeS003G021082F03LogY ^ 2) = N3.frac (6816613920886424487001) (5205634872985912646976601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6816613920886424487001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5205634872985912646976601 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G021082F03LogY ^ 2) * q11EdgeS003G021082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082F03LogY ^ 2) * q11EdgeS003G021082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082F03LogY ^ 2) * q11EdgeS003G021082F03LogH6)) = q11EdgeS003G021082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F03LogY ^ 2) 5 0 q11EdgeS003G021082F03LogH6 q11EdgeS003G021082F03LogH5 q11EdgeS003G021082F03LogH6_exact hBridge32
theorem q11EdgeS003G021082F03LogH4_exact : hsum (q11EdgeS003G021082F03LogY ^ 2) 4 2 = q11EdgeS003G021082F03LogH4 := by
  have hBridge1 : q11EdgeS003G021082F03LogY = N3.frac (82562787749) (2281586043301) := rfl
  have hInt2 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82562787749 : Int) * (82562787749 : Int) * (5205634872985912646976601 : Int) = (6816613920886424487001 : Int) * 2281586043301 * 2281586043301 := rfl
  have hBridge6 : (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) = N3.frac (6816613920886424487001) (5205634872985912646976601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F03LogY ^ 2) = (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) := pow_two q11EdgeS003G021082F03LogY
  have hBridge8 : (q11EdgeS003G021082F03LogY ^ 2) = N3.frac (6816613920886424487001) (5205634872985912646976601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F03LogH4 = N3.frac (57323333128133016937125620) (515357852425605352050683499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57261983602845039116742611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6816613920886424487001 : Int) * (1 : Int) * (57261983602845039116742611 : Int) = (6816613920886424487001 : Int) * 5205634872985912646976601 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G021082F03LogY ^ 2) * q11EdgeS003G021082F03LogH5) = N3.frac (6816613920886424487001) (57261983602845039116742611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57261983602845039116742611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (515357852425605352050683499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57261983602845039116742611 + (6816613920886424487001 : Int) * 9) * (515357852425605352050683499 : Int) = (57323333128133016937125620 : Int) * 9 * 57261983602845039116742611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082F03LogY ^ 2) * q11EdgeS003G021082F03LogH5)) = N3.frac (57323333128133016937125620) (515357852425605352050683499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (515357852425605352050683499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (515357852425605352050683499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57323333128133016937125620 : Int) * 515357852425605352050683499 = (57323333128133016937125620 : Int) * 515357852425605352050683499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082F03LogY ^ 2) * q11EdgeS003G021082F03LogH5)) = q11EdgeS003G021082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F03LogY ^ 2) 4 1 q11EdgeS003G021082F03LogH5 q11EdgeS003G021082F03LogH4 q11EdgeS003G021082F03LogH5_exact hBridge32
theorem q11EdgeS003G021082F03LogH3_exact : hsum (q11EdgeS003G021082F03LogY ^ 2) 3 3 = q11EdgeS003G021082F03LogH3 := by
  have hBridge1 : q11EdgeS003G021082F03LogY = N3.frac (82562787749) (2281586043301) := rfl
  have hInt2 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82562787749 : Int) * (82562787749 : Int) * (5205634872985912646976601 : Int) = (6816613920886424487001 : Int) * 2281586043301 * 2281586043301 := rfl
  have hBridge6 : (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) = N3.frac (6816613920886424487001) (5205634872985912646976601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F03LogY ^ 2) = (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) := pow_two q11EdgeS003G021082F03LogY
  have hBridge8 : (q11EdgeS003G021082F03LogY ^ 2) = N3.frac (6816613920886424487001) (5205634872985912646976601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F03LogH3 = N3.frac (2685500065868008721081165311687666721979537868266239) (18779353660577011815389858730606886445179745368648293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F03LogH4 = N3.frac (57323333128133016937125620) (515357852425605352050683499) := rfl
  have hInt19 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (515357852425605352050683499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2682764808653858830769979818658126635025677909806899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6816613920886424487001 : Int) * (57323333128133016937125620 : Int) * (2682764808653858830769979818658126635025677909806899 : Int) = (390751030592841473026499004220012421979994065620 : Int) * 5205634872985912646976601 * 515357852425605352050683499 := rfl
  have hBridge23 : ((q11EdgeS003G021082F03LogY ^ 2) * q11EdgeS003G021082F03LogH4) = N3.frac (390751030592841473026499004220012421979994065620) (2682764808653858830769979818658126635025677909806899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2682764808653858830769979818658126635025677909806899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18779353660577011815389858730606886445179745368648293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2682764808653858830769979818658126635025677909806899 + (390751030592841473026499004220012421979994065620 : Int) * 7) * (18779353660577011815389858730606886445179745368648293 : Int) = (2685500065868008721081165311687666721979537868266239 : Int) * 7 * 2682764808653858830769979818658126635025677909806899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082F03LogY ^ 2) * q11EdgeS003G021082F03LogH4)) = N3.frac (2685500065868008721081165311687666721979537868266239) (18779353660577011815389858730606886445179745368648293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18779353660577011815389858730606886445179745368648293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18779353660577011815389858730606886445179745368648293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2685500065868008721081165311687666721979537868266239 : Int) * 18779353660577011815389858730606886445179745368648293 = (2685500065868008721081165311687666721979537868266239 : Int) * 18779353660577011815389858730606886445179745368648293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082F03LogY ^ 2) * q11EdgeS003G021082F03LogH4)) = q11EdgeS003G021082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F03LogY ^ 2) 3 2 q11EdgeS003G021082F03LogH4 q11EdgeS003G021082F03LogH3 q11EdgeS003G021082F03LogH4_exact hBridge32
theorem q11EdgeS003G021082F03LogH2_exact : hsum (q11EdgeS003G021082F03LogY ^ 2) 2 4 = q11EdgeS003G021082F03LogH2 := by
  have hBridge1 : q11EdgeS003G021082F03LogY = N3.frac (82562787749) (2281586043301) := rfl
  have hInt2 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82562787749 : Int) * (82562787749 : Int) * (5205634872985912646976601 : Int) = (6816613920886424487001 : Int) * 2281586043301 * 2281586043301 := rfl
  have hBridge6 : (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) = N3.frac (6816613920886424487001) (5205634872985912646976601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F03LogY ^ 2) = (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) := pow_two q11EdgeS003G021082F03LogY
  have hBridge8 : (q11EdgeS003G021082F03LogY ^ 2) = N3.frac (6816613920886424487001) (5205634872985912646976601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F03LogH2 = N3.frac (97849988393303033014503835404427476529576499346431962866230483671894882888288) (488792291538176733118793390265791556304760934131370810776663822508902847960465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F03LogH3 = N3.frac (2685500065868008721081165311687666721979537868266239) (18779353660577011815389858730606886445179745368648293) := rfl
  have hInt19 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18779353660577011815389858730606886445179745368648293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97758458307635346623758678053158311260952186826274162155332764501780569592093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6816613920886424487001 : Int) * (2685500065868008721081165311687666721979537868266239 : Int) * (97758458307635346623758678053158311260952186826274162155332764501780569592093 : Int) = (18306017133537278149031470253833053724862504031560142179543834022862659239 : Int) * 5205634872985912646976601 * 18779353660577011815389858730606886445179745368648293 := rfl
  have hBridge23 : ((q11EdgeS003G021082F03LogY ^ 2) * q11EdgeS003G021082F03LogH3) = N3.frac (18306017133537278149031470253833053724862504031560142179543834022862659239) (97758458307635346623758678053158311260952186826274162155332764501780569592093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97758458307635346623758678053158311260952186826274162155332764501780569592093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (488792291538176733118793390265791556304760934131370810776663822508902847960465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97758458307635346623758678053158311260952186826274162155332764501780569592093 + (18306017133537278149031470253833053724862504031560142179543834022862659239 : Int) * 5) * (488792291538176733118793390265791556304760934131370810776663822508902847960465 : Int) = (97849988393303033014503835404427476529576499346431962866230483671894882888288 : Int) * 5 * 97758458307635346623758678053158311260952186826274162155332764501780569592093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082F03LogY ^ 2) * q11EdgeS003G021082F03LogH3)) = N3.frac (97849988393303033014503835404427476529576499346431962866230483671894882888288) (488792291538176733118793390265791556304760934131370810776663822508902847960465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (488792291538176733118793390265791556304760934131370810776663822508902847960465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (488792291538176733118793390265791556304760934131370810776663822508902847960465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (97849988393303033014503835404427476529576499346431962866230483671894882888288 : Int) * 488792291538176733118793390265791556304760934131370810776663822508902847960465 = (97849988393303033014503835404427476529576499346431962866230483671894882888288 : Int) * 488792291538176733118793390265791556304760934131370810776663822508902847960465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082F03LogY ^ 2) * q11EdgeS003G021082F03LogH3)) = q11EdgeS003G021082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F03LogY ^ 2) 2 3 q11EdgeS003G021082F03LogH3 q11EdgeS003G021082F03LogH2 q11EdgeS003G021082F03LogH3_exact hBridge32
theorem q11EdgeS003G021082F03LogH1_exact : hsum (q11EdgeS003G021082F03LogY ^ 2) 1 5 = q11EdgeS003G021082F03LogH1 := by
  have hBridge1 : q11EdgeS003G021082F03LogY = N3.frac (82562787749) (2281586043301) := rfl
  have hInt2 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82562787749 : Int) * (82562787749 : Int) * (5205634872985912646976601 : Int) = (6816613920886424487001 : Int) * 2281586043301 * 2281586043301 := rfl
  have hBridge6 : (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) = N3.frac (6816613920886424487001) (5205634872985912646976601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F03LogY ^ 2) = (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) := pow_two q11EdgeS003G021082F03LogY
  have hBridge8 : (q11EdgeS003G021082F03LogY ^ 2) = N3.frac (6816613920886424487001) (5205634872985912646976601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F03LogH1 = N3.frac (848825071752316972246852962052898439311039207232865283299174462499649620969761265464513068250733837443) (2544474198477829823194390464603970233648018918625406056387591938966780005280638112451134781761428079465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F03LogH2 = N3.frac (97849988393303033014503835404427476529576499346431962866230483671894882888288) (488792291538176733118793390265791556304760934131370810776663822508902847960465) := rfl
  have hInt19 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (488792291538176733118793390265791556304760934131370810776663822508902847960465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2544474198477829823194390464603970233648018918625406056387591938966780005280638112451134781761428079465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6816613920886424487001 : Int) * (97849988393303033014503835404427476529576499346431962866230483671894882888288 : Int) * (2544474198477829823194390464603970233648018918625406056387591938966780005280638112451134781761428079465 : Int) = (667005593040364515389473851575028095032901024396597836643816177389619209548561314134807663591144288 : Int) * 5205634872985912646976601 * 488792291538176733118793390265791556304760934131370810776663822508902847960465 := rfl
  have hBridge23 : ((q11EdgeS003G021082F03LogY ^ 2) * q11EdgeS003G021082F03LogH2) = N3.frac (667005593040364515389473851575028095032901024396597836643816177389619209548561314134807663591144288) (2544474198477829823194390464603970233648018918625406056387591938966780005280638112451134781761428079465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2544474198477829823194390464603970233648018918625406056387591938966780005280638112451134781761428079465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2544474198477829823194390464603970233648018918625406056387591938966780005280638112451134781761428079465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2544474198477829823194390464603970233648018918625406056387591938966780005280638112451134781761428079465 + (667005593040364515389473851575028095032901024396597836643816177389619209548561314134807663591144288 : Int) * 3) * (2544474198477829823194390464603970233648018918625406056387591938966780005280638112451134781761428079465 : Int) = (848825071752316972246852962052898439311039207232865283299174462499649620969761265464513068250733837443 : Int) * 3 * 2544474198477829823194390464603970233648018918625406056387591938966780005280638112451134781761428079465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082F03LogY ^ 2) * q11EdgeS003G021082F03LogH2)) = N3.frac (848825071752316972246852962052898439311039207232865283299174462499649620969761265464513068250733837443) (2544474198477829823194390464603970233648018918625406056387591938966780005280638112451134781761428079465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2544474198477829823194390464603970233648018918625406056387591938966780005280638112451134781761428079465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2544474198477829823194390464603970233648018918625406056387591938966780005280638112451134781761428079465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (848825071752316972246852962052898439311039207232865283299174462499649620969761265464513068250733837443 : Int) * 2544474198477829823194390464603970233648018918625406056387591938966780005280638112451134781761428079465 = (848825071752316972246852962052898439311039207232865283299174462499649620969761265464513068250733837443 : Int) * 2544474198477829823194390464603970233648018918625406056387591938966780005280638112451134781761428079465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082F03LogY ^ 2) * q11EdgeS003G021082F03LogH2)) = q11EdgeS003G021082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F03LogY ^ 2) 1 4 q11EdgeS003G021082F03LogH2 q11EdgeS003G021082F03LogH1 q11EdgeS003G021082F03LogH2_exact hBridge32
theorem q11EdgeS003G021082F03LogH0_exact : hsum (q11EdgeS003G021082F03LogY ^ 2) 0 6 = q11EdgeS003G021082F03LogH0 := by
  have hBridge1 : q11EdgeS003G021082F03LogY = N3.frac (82562787749) (2281586043301) := rfl
  have hInt2 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82562787749 : Int) * (82562787749 : Int) * (5205634872985912646976601 : Int) = (6816613920886424487001 : Int) * 2281586043301 * 2281586043301 := rfl
  have hBridge6 : (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) = N3.frac (6816613920886424487001) (5205634872985912646976601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F03LogY ^ 2) = (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) := pow_two q11EdgeS003G021082F03LogY
  have hBridge8 : (q11EdgeS003G021082F03LogY ^ 2) = N3.frac (6816613920886424487001) (5205634872985912646976601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F03LogH0 = N3.frac (13251389733809573800681307643523229957873427936684583326794938123920651238087574411249561409630552578530947269295886041624176908) (13245603621009069538687255857357649876404449613796002571162168637417571795230421160880908829861619894629923881047028838223598465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F03LogH1 = N3.frac (848825071752316972246852962052898439311039207232865283299174462499649620969761265464513068250733837443) (2544474198477829823194390464603970233648018918625406056387591938966780005280638112451134781761428079465) := rfl
  have hInt19 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2544474198477829823194390464603970233648018918625406056387591938966780005280638112451134781761428079465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13245603621009069538687255857357649876404449613796002571162168637417571795230421160880908829861619894629923881047028838223598465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6816613920886424487001 : Int) * (848825071752316972246852962052898439311039207232865283299174462499649620969761265464513068250733837443 : Int) * (13245603621009069538687255857357649876404449613796002571162168637417571795230421160880908829861619894629923881047028838223598465 : Int) = (5786112800504261994051786165580081468978322888580755632769486503079442857153250368652579768932683901023388248857203400578443 : Int) * 5205634872985912646976601 * 2544474198477829823194390464603970233648018918625406056387591938966780005280638112451134781761428079465 := rfl
  have hBridge23 : ((q11EdgeS003G021082F03LogY ^ 2) * q11EdgeS003G021082F03LogH1) = N3.frac (5786112800504261994051786165580081468978322888580755632769486503079442857153250368652579768932683901023388248857203400578443) (13245603621009069538687255857357649876404449613796002571162168637417571795230421160880908829861619894629923881047028838223598465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13245603621009069538687255857357649876404449613796002571162168637417571795230421160880908829861619894629923881047028838223598465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13245603621009069538687255857357649876404449613796002571162168637417571795230421160880908829861619894629923881047028838223598465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13245603621009069538687255857357649876404449613796002571162168637417571795230421160880908829861619894629923881047028838223598465 + (5786112800504261994051786165580081468978322888580755632769486503079442857153250368652579768932683901023388248857203400578443 : Int) * 1) * (13245603621009069538687255857357649876404449613796002571162168637417571795230421160880908829861619894629923881047028838223598465 : Int) = (13251389733809573800681307643523229957873427936684583326794938123920651238087574411249561409630552578530947269295886041624176908 : Int) * 1 * 13245603621009069538687255857357649876404449613796002571162168637417571795230421160880908829861619894629923881047028838223598465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082F03LogY ^ 2) * q11EdgeS003G021082F03LogH1)) = N3.frac (13251389733809573800681307643523229957873427936684583326794938123920651238087574411249561409630552578530947269295886041624176908) (13245603621009069538687255857357649876404449613796002571162168637417571795230421160880908829861619894629923881047028838223598465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13245603621009069538687255857357649876404449613796002571162168637417571795230421160880908829861619894629923881047028838223598465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13245603621009069538687255857357649876404449613796002571162168637417571795230421160880908829861619894629923881047028838223598465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13251389733809573800681307643523229957873427936684583326794938123920651238087574411249561409630552578530947269295886041624176908 : Int) * 13245603621009069538687255857357649876404449613796002571162168637417571795230421160880908829861619894629923881047028838223598465 = (13251389733809573800681307643523229957873427936684583326794938123920651238087574411249561409630552578530947269295886041624176908 : Int) * 13245603621009069538687255857357649876404449613796002571162168637417571795230421160880908829861619894629923881047028838223598465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082F03LogY ^ 2) * q11EdgeS003G021082F03LogH1)) = q11EdgeS003G021082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F03LogY ^ 2) 0 5 q11EdgeS003G021082F03LogH1 q11EdgeS003G021082F03LogH0 q11EdgeS003G021082F03LogH1_exact hBridge32
theorem q11EdgeS003G021082F03LogP0_exact : (q11EdgeS003G021082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G021082F03LogP0 := by
  have hBridge1 : q11EdgeS003G021082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G021082F03LogP1_exact : (q11EdgeS003G021082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G021082F03LogP1 := by
  have hBridge1 : q11EdgeS003G021082F03LogP1 = N3.frac (6816613920886424487001) (5205634872985912646976601) := rfl
  have hBridge2 : q11EdgeS003G021082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082F03LogY = N3.frac (82562787749) (2281586043301) := rfl
  have hInt4 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (82562787749 : Int) * (82562787749 : Int) * (5205634872985912646976601 : Int) = (6816613920886424487001 : Int) * 2281586043301 * 2281586043301 := rfl
  have hBridge8 : (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) = N3.frac (6816613920886424487001) (5205634872985912646976601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F03LogY ^ 2) = (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) := pow_two q11EdgeS003G021082F03LogY
  have hBridge10 : (q11EdgeS003G021082F03LogY ^ 2) = N3.frac (6816613920886424487001) (5205634872985912646976601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6816613920886424487001 : Int) * (5205634872985912646976601 : Int) = (6816613920886424487001 : Int) * 1 * 5205634872985912646976601 := rfl
  have hBridge15 : (q11EdgeS003G021082F03LogP0 * (q11EdgeS003G021082F03LogY ^ 2)) = N3.frac (6816613920886424487001) (5205634872985912646976601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6816613920886424487001 : Int) * 5205634872985912646976601 = (6816613920886424487001 : Int) * 5205634872985912646976601 := rfl
  have hBridge19 : (q11EdgeS003G021082F03LogP0 * (q11EdgeS003G021082F03LogY ^ 2)) = q11EdgeS003G021082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F03LogY ^ 2) 0 q11EdgeS003G021082F03LogP0 q11EdgeS003G021082F03LogP1 q11EdgeS003G021082F03LogP0_exact hBridge19
theorem q11EdgeS003G021082F03LogP2_exact : (q11EdgeS003G021082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G021082F03LogP2 := by
  have hBridge1 : q11EdgeS003G021082F03LogP2 = N3.frac (46466225346422593395025499678994986017974001) (27098634430847058896666462814728551868946241513201) := rfl
  have hBridge2 : q11EdgeS003G021082F03LogP1 = N3.frac (6816613920886424487001) (5205634872985912646976601) := rfl
  have hBridge3 : q11EdgeS003G021082F03LogY = N3.frac (82562787749) (2281586043301) := rfl
  have hInt4 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (82562787749 : Int) * (82562787749 : Int) * (5205634872985912646976601 : Int) = (6816613920886424487001 : Int) * 2281586043301 * 2281586043301 := rfl
  have hBridge8 : (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) = N3.frac (6816613920886424487001) (5205634872985912646976601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F03LogY ^ 2) = (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) := pow_two q11EdgeS003G021082F03LogY
  have hBridge10 : (q11EdgeS003G021082F03LogY ^ 2) = N3.frac (6816613920886424487001) (5205634872985912646976601) := hBridge9.trans hBridge8
  have hInt11 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27098634430847058896666462814728551868946241513201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6816613920886424487001 : Int) * (6816613920886424487001 : Int) * (27098634430847058896666462814728551868946241513201 : Int) = (46466225346422593395025499678994986017974001 : Int) * 5205634872985912646976601 * 5205634872985912646976601 := rfl
  have hBridge15 : (q11EdgeS003G021082F03LogP1 * (q11EdgeS003G021082F03LogY ^ 2)) = N3.frac (46466225346422593395025499678994986017974001) (27098634430847058896666462814728551868946241513201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27098634430847058896666462814728551868946241513201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27098634430847058896666462814728551868946241513201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46466225346422593395025499678994986017974001 : Int) * 27098634430847058896666462814728551868946241513201 = (46466225346422593395025499678994986017974001 : Int) * 27098634430847058896666462814728551868946241513201 := rfl
  have hBridge19 : (q11EdgeS003G021082F03LogP1 * (q11EdgeS003G021082F03LogY ^ 2)) = q11EdgeS003G021082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F03LogY ^ 2) 1 q11EdgeS003G021082F03LogP1 q11EdgeS003G021082F03LogP2 q11EdgeS003G021082F03LogP1_exact hBridge19
theorem q11EdgeS003G021082F03LogP3_exact : (q11EdgeS003G021082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G021082F03LogP3 := by
  have hBridge1 : q11EdgeS003G021082F03LogP3 = N3.frac (316742318547469872304606390727534242798593766070927691601780461001) (141065596403514208692292464723172166321720327310640926631071810247879609801) := rfl
  have hBridge2 : q11EdgeS003G021082F03LogP2 = N3.frac (46466225346422593395025499678994986017974001) (27098634430847058896666462814728551868946241513201) := rfl
  have hBridge3 : q11EdgeS003G021082F03LogY = N3.frac (82562787749) (2281586043301) := rfl
  have hInt4 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (82562787749 : Int) * (82562787749 : Int) * (5205634872985912646976601 : Int) = (6816613920886424487001 : Int) * 2281586043301 * 2281586043301 := rfl
  have hBridge8 : (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) = N3.frac (6816613920886424487001) (5205634872985912646976601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F03LogY ^ 2) = (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) := pow_two q11EdgeS003G021082F03LogY
  have hBridge10 : (q11EdgeS003G021082F03LogY ^ 2) = N3.frac (6816613920886424487001) (5205634872985912646976601) := hBridge9.trans hBridge8
  have hInt11 : (27098634430847058896666462814728551868946241513201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (141065596403514208692292464723172166321720327310640926631071810247879609801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46466225346422593395025499678994986017974001 : Int) * (6816613920886424487001 : Int) * (141065596403514208692292464723172166321720327310640926631071810247879609801 : Int) = (316742318547469872304606390727534242798593766070927691601780461001 : Int) * 27098634430847058896666462814728551868946241513201 * 5205634872985912646976601 := rfl
  have hBridge15 : (q11EdgeS003G021082F03LogP2 * (q11EdgeS003G021082F03LogY ^ 2)) = N3.frac (316742318547469872304606390727534242798593766070927691601780461001) (141065596403514208692292464723172166321720327310640926631071810247879609801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (141065596403514208692292464723172166321720327310640926631071810247879609801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (141065596403514208692292464723172166321720327310640926631071810247879609801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (316742318547469872304606390727534242798593766070927691601780461001 : Int) * 141065596403514208692292464723172166321720327310640926631071810247879609801 = (316742318547469872304606390727534242798593766070927691601780461001 : Int) * 141065596403514208692292464723172166321720327310640926631071810247879609801 := rfl
  have hBridge19 : (q11EdgeS003G021082F03LogP2 * (q11EdgeS003G021082F03LogY ^ 2)) = q11EdgeS003G021082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F03LogY ^ 2) 2 q11EdgeS003G021082F03LogP2 q11EdgeS003G021082F03LogP3 q11EdgeS003G021082F03LogP2_exact hBridge19
theorem q11EdgeS003G021082F03LogP4_exact : (q11EdgeS003G021082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G021082F03LogP4 := by
  have hBridge1 : q11EdgeS003G021082F03LogP4 = N3.frac (2159110097944525459562150712178382544247434726562713867539782465651707115041036711948001) (734335988016689703663604751689457498888317148232440420313879347465160174684166843420240918257266401) := rfl
  have hBridge2 : q11EdgeS003G021082F03LogP3 = N3.frac (316742318547469872304606390727534242798593766070927691601780461001) (141065596403514208692292464723172166321720327310640926631071810247879609801) := rfl
  have hBridge3 : q11EdgeS003G021082F03LogY = N3.frac (82562787749) (2281586043301) := rfl
  have hInt4 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (82562787749 : Int) * (82562787749 : Int) * (5205634872985912646976601 : Int) = (6816613920886424487001 : Int) * 2281586043301 * 2281586043301 := rfl
  have hBridge8 : (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) = N3.frac (6816613920886424487001) (5205634872985912646976601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F03LogY ^ 2) = (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) := pow_two q11EdgeS003G021082F03LogY
  have hBridge10 : (q11EdgeS003G021082F03LogY ^ 2) = N3.frac (6816613920886424487001) (5205634872985912646976601) := hBridge9.trans hBridge8
  have hInt11 : (141065596403514208692292464723172166321720327310640926631071810247879609801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (734335988016689703663604751689457498888317148232440420313879347465160174684166843420240918257266401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (316742318547469872304606390727534242798593766070927691601780461001 : Int) * (6816613920886424487001 : Int) * (734335988016689703663604751689457498888317148232440420313879347465160174684166843420240918257266401 : Int) = (2159110097944525459562150712178382544247434726562713867539782465651707115041036711948001 : Int) * 141065596403514208692292464723172166321720327310640926631071810247879609801 * 5205634872985912646976601 := rfl
  have hBridge15 : (q11EdgeS003G021082F03LogP3 * (q11EdgeS003G021082F03LogY ^ 2)) = N3.frac (2159110097944525459562150712178382544247434726562713867539782465651707115041036711948001) (734335988016689703663604751689457498888317148232440420313879347465160174684166843420240918257266401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (734335988016689703663604751689457498888317148232440420313879347465160174684166843420240918257266401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (734335988016689703663604751689457498888317148232440420313879347465160174684166843420240918257266401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2159110097944525459562150712178382544247434726562713867539782465651707115041036711948001 : Int) * 734335988016689703663604751689457498888317148232440420313879347465160174684166843420240918257266401 = (2159110097944525459562150712178382544247434726562713867539782465651707115041036711948001 : Int) * 734335988016689703663604751689457498888317148232440420313879347465160174684166843420240918257266401 := rfl
  have hBridge19 : (q11EdgeS003G021082F03LogP3 * (q11EdgeS003G021082F03LogY ^ 2)) = q11EdgeS003G021082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F03LogY ^ 2) 3 q11EdgeS003G021082F03LogP3 q11EdgeS003G021082F03LogP4 q11EdgeS003G021082F03LogP3_exact hBridge19
theorem q11EdgeS003G021082F03LogP5_exact : (q11EdgeS003G021082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G021082F03LogP5 := by
  have hBridge1 : q11EdgeS003G021082F03LogP5 = N3.frac (14717819950375103696394908494821839189321049031365254613552303657221648930226221604485926591225634593812435001) (3822685027708245177110319150752568506898831057372583714621116489875201095304594851625081913379976881567077599147771670483001) := rfl
  have hBridge2 : q11EdgeS003G021082F03LogP4 = N3.frac (2159110097944525459562150712178382544247434726562713867539782465651707115041036711948001) (734335988016689703663604751689457498888317148232440420313879347465160174684166843420240918257266401) := rfl
  have hBridge3 : q11EdgeS003G021082F03LogY = N3.frac (82562787749) (2281586043301) := rfl
  have hInt4 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (82562787749 : Int) * (82562787749 : Int) * (5205634872985912646976601 : Int) = (6816613920886424487001 : Int) * 2281586043301 * 2281586043301 := rfl
  have hBridge8 : (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) = N3.frac (6816613920886424487001) (5205634872985912646976601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F03LogY ^ 2) = (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) := pow_two q11EdgeS003G021082F03LogY
  have hBridge10 : (q11EdgeS003G021082F03LogY ^ 2) = N3.frac (6816613920886424487001) (5205634872985912646976601) := hBridge9.trans hBridge8
  have hInt11 : (734335988016689703663604751689457498888317148232440420313879347465160174684166843420240918257266401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3822685027708245177110319150752568506898831057372583714621116489875201095304594851625081913379976881567077599147771670483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2159110097944525459562150712178382544247434726562713867539782465651707115041036711948001 : Int) * (6816613920886424487001 : Int) * (3822685027708245177110319150752568506898831057372583714621116489875201095304594851625081913379976881567077599147771670483001 : Int) = (14717819950375103696394908494821839189321049031365254613552303657221648930226221604485926591225634593812435001 : Int) * 734335988016689703663604751689457498888317148232440420313879347465160174684166843420240918257266401 * 5205634872985912646976601 := rfl
  have hBridge15 : (q11EdgeS003G021082F03LogP4 * (q11EdgeS003G021082F03LogY ^ 2)) = N3.frac (14717819950375103696394908494821839189321049031365254613552303657221648930226221604485926591225634593812435001) (3822685027708245177110319150752568506898831057372583714621116489875201095304594851625081913379976881567077599147771670483001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3822685027708245177110319150752568506898831057372583714621116489875201095304594851625081913379976881567077599147771670483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3822685027708245177110319150752568506898831057372583714621116489875201095304594851625081913379976881567077599147771670483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14717819950375103696394908494821839189321049031365254613552303657221648930226221604485926591225634593812435001 : Int) * 3822685027708245177110319150752568506898831057372583714621116489875201095304594851625081913379976881567077599147771670483001 = (14717819950375103696394908494821839189321049031365254613552303657221648930226221604485926591225634593812435001 : Int) * 3822685027708245177110319150752568506898831057372583714621116489875201095304594851625081913379976881567077599147771670483001 := rfl
  have hBridge19 : (q11EdgeS003G021082F03LogP4 * (q11EdgeS003G021082F03LogY ^ 2)) = q11EdgeS003G021082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F03LogY ^ 2) 4 q11EdgeS003G021082F03LogP4 q11EdgeS003G021082F03LogP5 q11EdgeS003G021082F03LogP4_exact hBridge19
theorem q11EdgeS003G021082F03LogP6_exact : (q11EdgeS003G021082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G021082F03LogP6 := by
  have hBridge1 : q11EdgeS003G021082F03LogP6 = N3.frac (100325696358826877077573321634527832553558164044492139808203967537357849894767647240070600574481791231966718069572680624576081922001) (19899502488679160850116950901533468999115580029172359420058067394668318224019983128233654829146515587118495589667102593738399551865920575096015259601) := rfl
  have hBridge2 : q11EdgeS003G021082F03LogP5 = N3.frac (14717819950375103696394908494821839189321049031365254613552303657221648930226221604485926591225634593812435001) (3822685027708245177110319150752568506898831057372583714621116489875201095304594851625081913379976881567077599147771670483001) := rfl
  have hBridge3 : q11EdgeS003G021082F03LogY = N3.frac (82562787749) (2281586043301) := rfl
  have hInt4 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (82562787749 : Int) * (82562787749 : Int) * (5205634872985912646976601 : Int) = (6816613920886424487001 : Int) * 2281586043301 * 2281586043301 := rfl
  have hBridge8 : (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) = N3.frac (6816613920886424487001) (5205634872985912646976601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F03LogY ^ 2) = (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) := pow_two q11EdgeS003G021082F03LogY
  have hBridge10 : (q11EdgeS003G021082F03LogY ^ 2) = N3.frac (6816613920886424487001) (5205634872985912646976601) := hBridge9.trans hBridge8
  have hInt11 : (3822685027708245177110319150752568506898831057372583714621116489875201095304594851625081913379976881567077599147771670483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19899502488679160850116950901533468999115580029172359420058067394668318224019983128233654829146515587118495589667102593738399551865920575096015259601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14717819950375103696394908494821839189321049031365254613552303657221648930226221604485926591225634593812435001 : Int) * (6816613920886424487001 : Int) * (19899502488679160850116950901533468999115580029172359420058067394668318224019983128233654829146515587118495589667102593738399551865920575096015259601 : Int) = (100325696358826877077573321634527832553558164044492139808203967537357849894767647240070600574481791231966718069572680624576081922001 : Int) * 3822685027708245177110319150752568506898831057372583714621116489875201095304594851625081913379976881567077599147771670483001 * 5205634872985912646976601 := rfl
  have hBridge15 : (q11EdgeS003G021082F03LogP5 * (q11EdgeS003G021082F03LogY ^ 2)) = N3.frac (100325696358826877077573321634527832553558164044492139808203967537357849894767647240070600574481791231966718069572680624576081922001) (19899502488679160850116950901533468999115580029172359420058067394668318224019983128233654829146515587118495589667102593738399551865920575096015259601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19899502488679160850116950901533468999115580029172359420058067394668318224019983128233654829146515587118495589667102593738399551865920575096015259601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19899502488679160850116950901533468999115580029172359420058067394668318224019983128233654829146515587118495589667102593738399551865920575096015259601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100325696358826877077573321634527832553558164044492139808203967537357849894767647240070600574481791231966718069572680624576081922001 : Int) * 19899502488679160850116950901533468999115580029172359420058067394668318224019983128233654829146515587118495589667102593738399551865920575096015259601 = (100325696358826877077573321634527832553558164044492139808203967537357849894767647240070600574481791231966718069572680624576081922001 : Int) * 19899502488679160850116950901533468999115580029172359420058067394668318224019983128233654829146515587118495589667102593738399551865920575096015259601 := rfl
  have hBridge19 : (q11EdgeS003G021082F03LogP5 * (q11EdgeS003G021082F03LogY ^ 2)) = q11EdgeS003G021082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F03LogY ^ 2) 5 q11EdgeS003G021082F03LogP5 q11EdgeS003G021082F03LogP6 q11EdgeS003G021082F03LogP5_exact hBridge19
def q11EdgeS003G021082F03LogPositive : QI := ⟨((15196198469 : Rat) / 4294967296), ((1945113404033 : Rat) / 549755813888)⟩
theorem q11EdgeS003G021082F03LogPositive_exact : logPos q11EdgeS003G021082F03LogArgument q11EdgeS003G021082F03LogK = q11EdgeS003G021082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G021082F03LogArgument q11EdgeS003G021082F03LogK q11EdgeS003G021082F03LogDown q11EdgeS003G021082F03LogUp q11EdgeS003G021082F03LogY q11EdgeS003G021082F03LogH0 q11EdgeS003G021082F03LogP6 q11EdgeS003G021082F03LogPositive
    q11EdgeS003G021082F03LogDown_exact q11EdgeS003G021082F03LogUp_exact q11EdgeS003G021082F03LogY_exact q11EdgeS003G021082F03LogH0_exact q11EdgeS003G021082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F03LogDown = N3.frac (1182074415525) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G021082F03LogUp = N3.frac (591037207763) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G021082F03LogY = N3.frac (82562787749) (2281586043301) := rfl
  have hBridge7 : q11EdgeS003G021082F03LogH0 = N3.frac (13251389733809573800681307643523229957873427936684583326794938123920651238087574411249561409630552578530947269295886041624176908) (13245603621009069538687255857357649876404449613796002571162168637417571795230421160880908829861619894629923881047028838223598465) := rfl
  have hBridge8 : q11EdgeS003G021082F03LogP6 = N3.frac (100325696358826877077573321634527832553558164044492139808203967537357849894767647240070600574481791231966718069572680624576081922001) (19899502488679160850116950901533468999115580029172359420058067394668318224019983128233654829146515587118495589667102593738399551865920575096015259601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1182074415525 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1182074415524 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G021082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2281586043301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2281586043300 rfl
  have hInt15 : (0 : Int) * 2281586043301 ≤ (82562787749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82562787749 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G021082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13245603621009069538687255857357649876404449613796002571162168637417571795230421160880908829861619894629923881047028838223598465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30220984356791481325809021437262076830349719874731439049308315026664072130810872000042095940792887130747112565432900312104622851285527132965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82562787749 : Int) * (13251389733809573800681307643523229957873427936684583326794938123920651238087574411249561409630552578530947269295886041624176908 : Int) * (30220984356791481325809021437262076830349719874731439049308315026664072130810872000042095940792887130747112565432900312104622851285527132965 : Int) = (1094071677971797450889802034563979789562822042143536263970674780772848987888078470790241176532668557046835253622787383933508697282031100092 : Int) * 2281586043301 * 13245603621009069538687255857357649876404449613796002571162168637417571795230421160880908829861619894629923881047028838223598465 := rfl
  have hBridge21 : (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogH0) = N3.frac (1094071677971797450889802034563979789562822042143536263970674780772848987888078470790241176532668557046835253622787383933508697282031100092) (30220984356791481325809021437262076830349719874731439049308315026664072130810872000042095940792887130747112565432900312104622851285527132965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (30220984356791481325809021437262076830349719874731439049308315026664072130810872000042095940792887130747112565432900312104622851285527132965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30220984356791481325809021437262076830349719874731439049308315026664072130810872000042095940792887130747112565432900312104622851285527132965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1094071677971797450889802034563979789562822042143536263970674780772848987888078470790241176532668557046835253622787383933508697282031100092 : Int) * (30220984356791481325809021437262076830349719874731439049308315026664072130810872000042095940792887130747112565432900312104622851285527132965 : Int) = (2188143355943594901779604069127959579125644084287072527941349561545697975776156941580482353065337114093670507245574767867017394564062200184 : Int) * 1 * 30220984356791481325809021437262076830349719874731439049308315026664072130810872000042095940792887130747112565432900312104622851285527132965 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogH0)) = N3.frac (2188143355943594901779604069127959579125644084287072527941349561545697975776156941580482353065337114093670507245574767867017394564062200184) (30220984356791481325809021437262076830349719874731439049308315026664072130810872000042095940792887130747112565432900312104622851285527132965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19899502488679160850116950901533468999115580029172359420058067394668318224019983128233654829146515587118495589667102593738399551865920575096015259601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (45402427146803889149671277510540232387116860907142977682964941002666085760001704643903401022658569669224611316264183466612429491409997256597243894324563941982901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82562787749 : Int) * (100325696358826877077573321634527832553558164044492139808203967537357849894767647240070600574481791231966718069572680624576081922001 : Int) * (45402427146803889149671277510540232387116860907142977682964941002666085760001704643903401022658569669224611316264183466612429491409997256597243894324563941982901 : Int) = (8283169174244445594792199562096431188952435372731527931483577740686562389120703244754054643005897595150197367810252245535839804828204536365749 : Int) * 2281586043301 * 19899502488679160850116950901533468999115580029172359420058067394668318224019983128233654829146515587118495589667102593738399551865920575096015259601 := rfl
  have hBridge31 : (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogP6) = N3.frac (8283169174244445594792199562096431188952435372731527931483577740686562389120703244754054643005897595150197367810252245535839804828204536365749) (45402427146803889149671277510540232387116860907142977682964941002666085760001704643903401022658569669224611316264183466612429491409997256597243894324563941982901) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2281586043301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (82562787749 : Int) * (82562787749 : Int) * (5205634872985912646976601 : Int) = (6816613920886424487001 : Int) * 2281586043301 * 2281586043301 := rfl
  have hBridge36 : (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) = N3.frac (6816613920886424487001) (5205634872985912646976601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G021082F03LogY ^ 2) = (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogY) := pow_two q11EdgeS003G021082F03LogY
  have hBridge38 : (q11EdgeS003G021082F03LogY ^ 2) = N3.frac (6816613920886424487001) (5205634872985912646976601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5205634872985912646976601 - (6816613920886424487001 : Int) * 1) * (5205634872985912646976601 : Int) = (5198818259065026222489600 : Int) * 1 * 5205634872985912646976601 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G021082F03LogY ^ 2)) = N3.frac (5198818259065026222489600) (5205634872985912646976601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (45402427146803889149671277510540232387116860907142977682964941002666085760001704643903401022658569669224611316264183466612429491409997256597243894324563941982901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5205634872985912646976601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (45342974107072461825371691950489618761495304131637485740040690065747057446136722291598137853840452763020524220461182305526386035037971880767316545067705538969600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5198818259065026222489600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (8283169174244445594792199562096431188952435372731527931483577740686562389120703244754054643005897595150197367810252245535839804828204536365749 : Int) * 5205634872985912646976601 * (45342974107072461825371691950489618761495304131637485740040690065747057446136722291598137853840452763020524220461182305526386035037971880767316545067705538969600 : Int) = (8283169174244445594792199562096431188952435372731527931483577740686562389120703244754054643005897595150197367810252245535839804828204536365749 : Int) * 45402427146803889149671277510540232387116860907142977682964941002666085760001704643903401022658569669224611316264183466612429491409997256597243894324563941982901 * (5198818259065026222489600 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogP6) / ((1 : Rat) - (q11EdgeS003G021082F03LogY ^ 2))) = N3.frac (8283169174244445594792199562096431188952435372731527931483577740686562389120703244754054643005897595150197367810252245535839804828204536365749) (45342974107072461825371691950489618761495304131637485740040690065747057446136722291598137853840452763020524220461182305526386035037971880767316545067705538969600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (45342974107072461825371691950489618761495304131637485740040690065747057446136722291598137853840452763020524220461182305526386035037971880767316545067705538969600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (22671487053536230912685845975244809380747652065818742870020345032873528723068361145799068926920226381510262110230591152763193017518985940383658272533852769484800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (8283169174244445594792199562096431188952435372731527931483577740686562389120703244754054643005897595150197367810252245535839804828204536365749 : Int) * (22671487053536230912685845975244809380747652065818742870020345032873528723068361145799068926920226381510262110230591152763193017518985940383658272533852769484800 : Int) = (8283169174244445594792199562096431188952435372731527931483577740686562389120703244754054643005897595150197367810252245535839804828204536365749 : Int) * 1 * 45342974107072461825371691950489618761495304131637485740040690065747057446136722291598137853840452763020524220461182305526386035037971880767316545067705538969600 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogP6) / ((1 : Rat) - (q11EdgeS003G021082F03LogY ^ 2)))) = N3.frac (8283169174244445594792199562096431188952435372731527931483577740686562389120703244754054643005897595150197367810252245535839804828204536365749) (22671487053536230912685845975244809380747652065818742870020345032873528723068361145799068926920226381510262110230591152763193017518985940383658272533852769484800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G021082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G021082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G021082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G021082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((591037207763 : Int) * 1099511627776 - (1182074415525 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G021082F03LogUp - q11EdgeS003G021082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1182074415525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1182074415525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1182074415525 : Int) = (1 : Int) * 1099511627776 * (1182074415525 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G021082F03LogUp - q11EdgeS003G021082F03LogDown) / q11EdgeS003G021082F03LogDown) = N3.frac (1) (1182074415525) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (30220984356791481325809021437262076830349719874731439049308315026664072130810872000042095940792887130747112565432900312104622851285527132965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (22671487053536230912685845975244809380747652065818742870020345032873528723068361145799068926920226381510262110230591152763193017518985940383658272533852769484800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (581901501040763260092270046697950107439189736356014400330522189177087237225421269408842769124285810458763394162585172920921954116320639136513895661702221083443200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2188143355943594901779604069127959579125644084287072527941349561545697975776156941580482353065337114093670507245574767867017394564062200184 : Int) * 22671487053536230912685845975244809380747652065818742870020345032873528723068361145799068926920226381510262110230591152763193017518985940383658272533852769484800 - (8283169174244445594792199562096431188952435372731527931483577740686562389120703244754054643005897595150197367810252245535839804828204536365749 : Int) * 30220984356791481325809021437262076830349719874731439049308315026664072130810872000042095940792887130747112565432900312104622851285527132965) * (581901501040763260092270046697950107439189736356014400330522189177087237225421269408842769124285810458763394162585172920921954116320639136513895661702221083443200 : Int) = (42132443082708829588042529849964071439425640568307404535319081045314431271970328247521760559507206065000944241162588755574567368613179244034809371948446818679429 : Int) * 30220984356791481325809021437262076830349719874731439049308315026664072130810872000042095940792887130747112565432900312104622851285527132965 * 22671487053536230912685845975244809380747652065818742870020345032873528723068361145799068926920226381510262110230591152763193017518985940383658272533852769484800 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogP6) / ((1 : Rat) - (q11EdgeS003G021082F03LogY ^ 2))))) = N3.frac (42132443082708829588042529849964071439425640568307404535319081045314431271970328247521760559507206065000944241162588755574567368613179244034809371948446818679429) (581901501040763260092270046697950107439189736356014400330522189177087237225421269408842769124285810458763394162585172920921954116320639136513895661702221083443200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G021082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (581901501040763260092270046697950107439189736356014400330522189177087237225421269408842769124285810458763394162585172920921954116320639136513895661702221083443200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2219778064883282699936943232337761335140952058242852784463967091282223652745900228152628971573966256938031746530857745822608772721560055299811918875512012800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((42132443082708829588042529849964071439425640568307404535319081045314431271970328247521760559507206065000944241162588755574567368613179244034809371948446818679429 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 581901501040763260092270046697950107439189736356014400330522189177087237225421269408842769124285810458763394162585172920921954116320639136513895661702221083443200) * (2219778064883282699936943232337761335140952058242852784463967091282223652745900228152628971573966256938031746530857745822608772721560055299811918875512012800000000000000000000 : Int) = (7853887051135004057858637997424259992757057712620579318450841465503108589918788232941707189008686090082318383516917711918377213008151476147663894157243555383167051537718650813 : Int) * 581901501040763260092270046697950107439189736356014400330522189177087237225421269408842769124285810458763394162585172920921954116320639136513895661702221083443200 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogP6) / ((1 : Rat) - (q11EdgeS003G021082F03LogY ^ 2))))) + ((q11EdgeS003G021082F03LogK : Rat) * L2.lo)) = N3.frac (7853887051135004057858637997424259992757057712620579318450841465503108589918788232941707189008686090082318383516917711918377213008151476147663894157243555383167051537718650813) (2219778064883282699936943232337761335140952058242852784463967091282223652745900228152628971573966256938031746530857745822608772721560055299811918875512012800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (30220984356791481325809021437262076830349719874731439049308315026664072130810872000042095940792887130747112565432900312104622851285527132965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (22671487053536230912685845975244809380747652065818742870020345032873528723068361145799068926920226381510262110230591152763193017518985940383658272533852769484800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1745704503122289780276810140093850322317569209068043200991566567531261711676263808226528307372857431376290182487755518762765862348961917409541686985106663250329600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2188143355943594901779604069127959579125644084287072527941349561545697975776156941580482353065337114093670507245574767867017394564062200184 : Int) * 22671487053536230912685845975244809380747652065818742870020345032873528723068361145799068926920226381510262110230591152763193017518985940383658272533852769484800 + (8283169174244445594792199562096431188952435372731527931483577740686562389120703244754054643005897595150197367810252245535839804828204536365749 : Int) * 30220984356791481325809021437262076830349719874731439049308315026664072130810872000042095940792887130747112565432900312104622851285527132965) * (1745704503122289780276810140093850322317569209068043200991566567531261711676263808226528307372857431376290182487755518762765862348961917409541686985106663250329600 : Int) = (126397329248126490039735642383536835916275654267772616704632290536598595264381956808295889603109917887127247746395995919854096748618383544623758059388839056363633 : Int) * 30220984356791481325809021437262076830349719874731439049308315026664072130810872000042095940792887130747112565432900312104622851285527132965 * 22671487053536230912685845975244809380747652065818742870020345032873528723068361145799068926920226381510262110230591152763193017518985940383658272533852769484800 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogP6) / ((1 : Rat) - (q11EdgeS003G021082F03LogY ^ 2))))) = N3.frac (126397329248126490039735642383536835916275654267772616704632290536598595264381956808295889603109917887127247746395995919854096748618383544623758059388839056363633) (1745704503122289780276810140093850322317569209068043200991566567531261711676263808226528307372857431376290182487755518762765862348961917409541686985106663250329600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1745704503122289780276810140093850322317569209068043200991566567531261711676263808226528307372857431376290182487755518762765862348961917409541686985106663250329600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1182074415525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (193967167013587753364090015565983369146396578785338133443507396392362412408473756469614256374761936819587798054195057640307318038773546378837965220567407027814400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((126397329248126490039735642383536835916275654267772616704632290536598595264381956808295889603109917887127247746395995919854096748618383544623758059388839056363633 : Int) * 1182074415525 + (1 : Int) * 1745704503122289780276810140093850322317569209068043200991566567531261711676263808226528307372857431376290182487755518762765862348961917409541686985106663250329600) * (193967167013587753364090015565983369146396578785338133443507396392362412408473756469614256374761936819587798054195057640307318038773546378837965220567407027814400 : Int) = (14044147694400367158504596482087552552477984820648573189891546273745265722619522187547368171582900830166651969101828681839744238894718627465017642707977482999593 : Int) * 1745704503122289780276810140093850322317569209068043200991566567531261711676263808226528307372857431376290182487755518762765862348961917409541686985106663250329600 * 1182074415525 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogP6) / ((1 : Rat) - (q11EdgeS003G021082F03LogY ^ 2))))) + ((q11EdgeS003G021082F03LogUp - q11EdgeS003G021082F03LogDown) / q11EdgeS003G021082F03LogDown)) = N3.frac (14044147694400367158504596482087552552477984820648573189891546273745265722619522187547368171582900830166651969101828681839744238894718627465017642707977482999593) (193967167013587753364090015565983369146396578785338133443507396392362412408473756469614256374761936819587798054195057640307318038773546378837965220567407027814400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G021082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (193967167013587753364090015565983369146396578785338133443507396392362412408473756469614256374761936819587798054195057640307318038773546378837965220567407027814400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (739926021627760899978981077445920445046984019414284261487989030427407884248633409384209657191322085646010582176952581940869590907186685099937306291837337600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((14044147694400367158504596482087552552477984820648573189891546273745265722619522187547368171582900830166651969101828681839744238894718627465017642707977482999593 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 193967167013587753364090015565983369146396578785338133443507396392362412408473756469614256374761936819587798054195057640307318038773546378837965220567407027814400) * (739926021627760899978981077445920445046984019414284261487989030427407884248633409384209657191322085646010582176952581940869590907186685099937306291837337600000000000000000000 : Int) = (2617962350378960642030939186475483721491210684641948967523611566658717264929722686509802080150428275007988606567920942961844836483882602775851004532767668925433938390874518209 : Int) * 193967167013587753364090015565983369146396578785338133443507396392362412408473756469614256374761936819587798054195057640307318038773546378837965220567407027814400 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogP6) / ((1 : Rat) - (q11EdgeS003G021082F03LogY ^ 2))))) + ((q11EdgeS003G021082F03LogUp - q11EdgeS003G021082F03LogDown) / q11EdgeS003G021082F03LogDown)) + ((q11EdgeS003G021082F03LogK : Rat) * L2.hi)) = N3.frac (2617962350378960642030939186475483721491210684641948967523611566658717264929722686509802080150428275007988606567920942961844836483882602775851004532767668925433938390874518209) (739926021627760899978981077445920445046984019414284261487989030427407884248633409384209657191322085646010582176952581940869590907186685099937306291837337600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2219778064883282699936943232337761335140952058242852784463967091282223652745900228152628971573966256938031746530857745822608772721560055299811918875512012800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3890226808064 : Int) * 2219778064883282699936943232337761335140952058242852784463967091282223652745900228152628971573966256938031746530857745822608772721560055299811918875512012800000000000000000000 ≤ (7853887051135004057858637997424259992757057712620579318450841465503108589918788232941707189008686090082318383516917711918377213008151476147663894157243555383167051537718650813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 921313498669784639776976367725614647684176859292103630656834883848720218759980811019996900937920143137407254082809252939902932424518297947827551999701007167517616916175781888 rfl
  have hInt114 : (7853887051135004057858637997424259992757057712620579318450841465503108589918788232941707189008686090082318383516917711918377213008151476147663894157243555383167051537718650813 : Int) * 1099511627776 < ((3890226808064 : Int)+1) * 2219778064883282699936943232337761335140952058242852784463967091282223652745900228152628971573966256938031746530857745822608772721560055299811918875512012800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1298464566213498060159966864612146687456775198950749153807132207433503433985919417132632070636046113800624492448048492882705840297041757351984366875811005632482383083824218111 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogP6) / ((1 : Rat) - (q11EdgeS003G021082F03LogY ^ 2))))) + ((q11EdgeS003G021082F03LogK : Rat) * L2.lo))) = N3.frac (3890226808064) 1099511627776 := root129_rdn_cert (3890226808064 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (739926021627760899978981077445920445046984019414284261487989030427407884248633409384209657191322085646010582176952581940869590907186685099937306291837337600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3890226808066 : Int)-1) * 739926021627760899978981077445920445046984019414284261487989030427407884248633409384209657191322085646010582176952581940869590907186685099937306291837337600000000000000000000 < (2617962350378960642030939186475483721491210684641948967523611566658717264929722686509802080150428275007988606567920942961844836483882602775851004532767668925433938390874518209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255424464232704972246655342738413146537659580023340195918613190657890261615889417643421337551031607698178847369395617047107321166151470159526774793114623304939660137342173183 rfl
  have hInt118 : (2617962350378960642030939186475483721491210684641948967523611566658717264929722686509802080150428275007988606567920942961844836483882602775851004532767668925433938390874518209 : Int) * 1099511627776 ≤ (3890226808066 : Int) * 739926021627760899978981077445920445046984019414284261487989030427407884248633409384209657191322085646010582176952581940869590907186685099937306291837337600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 484501557395055927732325734707507298509324439390944065569375839769517622632743991740788319640290477947831734807556964893762269741035214940410531498722714295060339862657826816 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogP6) / ((1 : Rat) - (q11EdgeS003G021082F03LogY ^ 2))))) + ((q11EdgeS003G021082F03LogUp - q11EdgeS003G021082F03LogDown) / q11EdgeS003G021082F03LogDown)) + ((q11EdgeS003G021082F03LogK : Rat) * L2.hi))) = N3.frac (3890226808066) 1099511627776 := root129_rup_cert (3890226808066 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G021082F03LogPositive.lo = N3.frac (15196198469) (4294967296) := rfl
  have hBridge121 : q11EdgeS003G021082F03LogPositive.hi = N3.frac (1945113404033) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3890226808064 : Int) * 4294967296 = (15196198469 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogP6) / ((1 : Rat) - (q11EdgeS003G021082F03LogY ^ 2))))) + ((q11EdgeS003G021082F03LogK : Rat) * L2.lo))) = q11EdgeS003G021082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3890226808066 : Int) * 549755813888 = (1945113404033 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082F03LogY * q11EdgeS003G021082F03LogP6) / ((1 : Rat) - (q11EdgeS003G021082F03LogY ^ 2))))) + ((q11EdgeS003G021082F03LogUp - q11EdgeS003G021082F03LogDown) / q11EdgeS003G021082F03LogDown)) + ((q11EdgeS003G021082F03LogK : Rat) * L2.hi))) = q11EdgeS003G021082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G021082F03LogValue : QI := ⟨((15196198469 : Rat) / 4294967296), ((1945113404033 : Rat) / 549755813888)⟩
theorem q11EdgeS003G021082F03LogValue_exact : logI q11EdgeS003G021082F03LogArgument = q11EdgeS003G021082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G021082F03LogArgument q11EdgeS003G021082F03LogK q11EdgeS003G021082F03LogPositive q11EdgeS003G021082F03LogValue q11EdgeS003G021082F03LogK_exact q11EdgeS003G021082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F03LogArgument = N3.frac (894366564490472281213555861691421175964295241) (25996841448704501507676213099570156025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25996841448704501507676213099570156025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25996841448704501507676213099570156024999999 rfl
  have hInt7 : (0 : Int) * 25996841448704501507676213099570156025000000 < (894366564490472281213555861691421175964295241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 894366564490472281213555861691421175964295240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G021082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082F03LogPositive.lo = N3.frac (15196198469) (4294967296) := rfl
  have hBridge10 : q11EdgeS003G021082F03LogPositive.hi = N3.frac (1945113404033) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G021082F03LogValue.lo = N3.frac (15196198469) (4294967296) := rfl
  have hBridge12 : q11EdgeS003G021082F03LogValue.hi = N3.frac (1945113404033) (549755813888) := rfl
  have hInt13 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (15196198469 : Int) * 4294967296 = (15196198469 : Int) * 4294967296 := rfl
  have hBridge16 : q11EdgeS003G021082F03LogPositive.lo = q11EdgeS003G021082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1945113404033 : Int) * 549755813888 = (1945113404033 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G021082F03LogPositive.hi = q11EdgeS003G021082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G021082F03AtanMagnitude : Rat := ((29862658030253962379421 : Rat) / 1608794535850000000000)
def q11EdgeS003G021082F03AtanReduced : Rat := ((1608794535850000000000 : Rat) / 29862658030253962379421)
def q11EdgeS003G021082F03AtanRatio : Rat := ((1608794535850000000000 : Rat) / 29862658030253962379421)
def q11EdgeS003G021082F03AtanDown : Rat := ((29617060495 : Rat) / 549755813888)
def q11EdgeS003G021082F03AtanUp : Rat := ((59234120991 : Rat) / 1099511627776)
def q11EdgeS003G021082F03AtanIndex : Nat := 0
theorem q11EdgeS003G021082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G021082F03AtanArgument = q11EdgeS003G021082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G021082F03AtanArgument = N3.frac (29862658030253962379421) (1608794535850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (0 : Int) * 1608794535850000000000 ≤ (29862658030253962379421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29862658030253962379421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G021082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G021082F03AtanMagnitude = N3.frac (29862658030253962379421) (1608794535850000000000) := rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29862658030253962379421 : Int) * 1608794535850000000000 = (29862658030253962379421 : Int) * 1608794535850000000000 := rfl
  have hBridge11 : q11EdgeS003G021082F03AtanArgument = q11EdgeS003G021082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G021082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G021082F03AtanMagnitude = q11EdgeS003G021082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G021082F03AtanMagnitude = N3.frac (29862658030253962379421) (1608794535850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (1 : Int) * 1608794535850000000000 < (29862658030253962379421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28253863494403962379420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G021082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29862658030253962379421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29862658030253962379421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1608794535850000000000 * (29862658030253962379421 : Int) = (1608794535850000000000 : Int) * 1 * (29862658030253962379421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G021082F03AtanMagnitude) = N3.frac (1608794535850000000000) (29862658030253962379421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G021082F03AtanReduced = N3.frac (1608794535850000000000) (29862658030253962379421) := rfl
  have hInt14 : (29862658030253962379421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29862658030253962379421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1608794535850000000000 : Int) * 29862658030253962379421 = (1608794535850000000000 : Int) * 29862658030253962379421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G021082F03AtanMagnitude) = q11EdgeS003G021082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G021082F03AtanIndex_exact : atIdx q11EdgeS003G021082F03AtanReduced = q11EdgeS003G021082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G021082F03AtanReduced = N3.frac (1608794535850000000000) (29862658030253962379421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29862658030253962379421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29862658030253962379420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1608794535850000000000 : Int) * 8 < (1 : Int) * 29862658030253962379421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16992301743453962379420 rfl
  have hBridge13 : q11EdgeS003G021082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G021082F03AtanIndex]
theorem q11EdgeS003G021082F03AtanRatio_exact : (q11EdgeS003G021082F03AtanReduced - (q11EdgeS003G021082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G021082F03AtanReduced * ((q11EdgeS003G021082F03AtanIndex : Rat) / 4)) = q11EdgeS003G021082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G021082F03AtanReduced = N3.frac (1608794535850000000000) (29862658030253962379421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G021082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G021082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G021082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G021082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29862658030253962379421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29862658030253962379421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1608794535850000000000 : Int) * 1 - (0 : Int) * 29862658030253962379421) * (29862658030253962379421 : Int) = (1608794535850000000000 : Int) * 29862658030253962379421 * 1 := rfl
  have hBridge16 : (q11EdgeS003G021082F03AtanReduced - ((q11EdgeS003G021082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1608794535850000000000) (29862658030253962379421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29862658030253962379421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1608794535850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29862658030253962379421 * 1 := rfl
  have hBridge22 : (q11EdgeS003G021082F03AtanReduced * ((q11EdgeS003G021082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G021082F03AtanReduced * ((q11EdgeS003G021082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29862658030253962379421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29862658030253962379421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1608794535850000000000 : Int) * 1 * (29862658030253962379421 : Int) = (1608794535850000000000 : Int) * 29862658030253962379421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082F03AtanReduced - ((q11EdgeS003G021082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082F03AtanReduced * ((q11EdgeS003G021082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1608794535850000000000) (29862658030253962379421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G021082F03AtanRatio = N3.frac (1608794535850000000000) (29862658030253962379421) := rfl
  have hInt35 : (29862658030253962379421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29862658030253962379421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1608794535850000000000 : Int) * 29862658030253962379421 = (1608794535850000000000 : Int) * 29862658030253962379421 := rfl
  have hBridge38 : ((q11EdgeS003G021082F03AtanReduced - ((q11EdgeS003G021082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082F03AtanReduced * ((q11EdgeS003G021082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G021082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G021082F03AtanDown_exact : rdn q11EdgeS003G021082F03AtanRatio = q11EdgeS003G021082F03AtanDown := by
  have hBridge1 : q11EdgeS003G021082F03AtanRatio = N3.frac (1608794535850000000000) (29862658030253962379421) := rfl
  have hInt2 : 0 < (29862658030253962379421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (59234120990 : Int) * 29862658030253962379421 ≤ (1608794535850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22509599760068199853210 rfl
  have hInt4 : (1608794535850000000000 : Int) * 1099511627776 < ((59234120990 : Int)+1) * 29862658030253962379421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7353058270185762526210 rfl
  have hBridge5 : (rdn q11EdgeS003G021082F03AtanRatio) = N3.frac (59234120990) 1099511627776 := root129_rdn_cert (59234120990 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082F03AtanDown = N3.frac (29617060495) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59234120990 : Int) * 549755813888 = (29617060495 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G021082F03AtanRatio) = q11EdgeS003G021082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G021082F03AtanUp_exact : rup q11EdgeS003G021082F03AtanRatio = q11EdgeS003G021082F03AtanUp := by
  have hBridge1 : q11EdgeS003G021082F03AtanRatio = N3.frac (1608794535850000000000) (29862658030253962379421) := rfl
  have hInt2 : 0 < (29862658030253962379421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((59234120991 : Int)-1) * 29862658030253962379421 < (1608794535850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22509599760068199853209 rfl
  have hInt4 : (1608794535850000000000 : Int) * 1099511627776 ≤ (59234120991 : Int) * 29862658030253962379421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7353058270185762526211 rfl
  have hBridge5 : (rup q11EdgeS003G021082F03AtanRatio) = N3.frac (59234120991) 1099511627776 := root129_rup_cert (59234120991 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082F03AtanUp = N3.frac (59234120991) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59234120991 : Int) * 1099511627776 = (59234120991 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G021082F03AtanRatio) = q11EdgeS003G021082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G021082F03AtanH0 : Rat := ((158715460328333143297606949937165870432462611673704287625313506236371258462142897741514005250775280799832359281294307587 : Rat) / (63 * 2 ^ 390))
def q11EdgeS003G021082F03AtanH1 : Rat := ((174913195719476956560788737306490931699103695216207137801851587673531617992404145997039670081181 : Rat) / (63 * 2 ^ 312))
def q11EdgeS003G021082F03AtanH2 : Rat := ((1735642614115369174390193166373509043685864434896724040879906749140853967 : Rat) / (315 * 2 ^ 234))
def q11EdgeS003G021082F03AtanH3 : Rat := ((820243318587533952184558244397946387056720208349 : Rat) / (63 * 2 ^ 156))
def q11EdgeS003G021082F03AtanH4 : Rat := ((301513770135359074876069 : Rat) / (9 * 2 ^ 78))
def q11EdgeS003G021082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082F03AtanP1 : Rat := ((877170272364489645025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G021082F03AtanP2 : Rat := ((769427686719992946268378094930450507250625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G021082F03AtanP3 : Rat := ((674919093524955424921291734084850122731254360871111494959390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G021082F03AtanP4 : Rat := ((592018965091279609685590827787069315956461485091141612442749982060445365696562890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G021082F03AtanP5 : Rat := ((519301436854061022490151912548010302637888062292960848032880122283220045965230389670784019866494150390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G021082F03AtanP6 : Rat := ((455515782804547527782193825268182422386627707585596051695198508862292834054563110518018617382992571599134438267117871337890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G021082F03AtanH6_exact : hsum (-q11EdgeS003G021082F03AtanDown ^ 2) 6 0 = q11EdgeS003G021082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G021082F03AtanDown = N3.frac (29617060495) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29617060495 : Int) * (29617060495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877170272364489645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F03AtanDown ^ 2) = (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) := pow_two q11EdgeS003G021082F03AtanDown
  have hBridge8 : (q11EdgeS003G021082F03AtanDown ^ 2) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F03AtanDown ^ 2)) = N3.frac (-877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G021082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G021082F03AtanH5_exact : hsum (-q11EdgeS003G021082F03AtanDown ^ 2) 5 1 = q11EdgeS003G021082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G021082F03AtanDown = N3.frac (29617060495) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29617060495 : Int) * (29617060495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877170272364489645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F03AtanDown ^ 2) = (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) := pow_two q11EdgeS003G021082F03AtanDown
  have hBridge8 : (q11EdgeS003G021082F03AtanDown ^ 2) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F03AtanDown ^ 2)) = N3.frac (-877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-877170272364489645025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F03AtanDown ^ 2)) * q11EdgeS003G021082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082F03AtanDown ^ 2)) * q11EdgeS003G021082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082F03AtanDown ^ 2)) * q11EdgeS003G021082F03AtanH6)) = q11EdgeS003G021082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F03AtanDown ^ 2) 5 0 q11EdgeS003G021082F03AtanH6 q11EdgeS003G021082F03AtanH5 q11EdgeS003G021082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6208e3a9f8f71bfa : q11EdgeS003G021082F03AtanH4 = N3.frac (301513770135359074876069) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G021082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F03AtanH4_exact : hsum (-q11EdgeS003G021082F03AtanDown ^ 2) 4 2 = q11EdgeS003G021082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G021082F03AtanDown = N3.frac (29617060495) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29617060495 : Int) * (29617060495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877170272364489645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F03AtanDown ^ 2) = (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) := pow_two q11EdgeS003G021082F03AtanDown
  have hBridge8 : (q11EdgeS003G021082F03AtanDown ^ 2) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F03AtanDown ^ 2)) = N3.frac (-877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F03AtanH4 = N3.frac (301513770135359074876069) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6208e3a9f8f71bfa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-877170272364489645025 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-79742752033135422275 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F03AtanDown ^ 2)) * q11EdgeS003G021082F03AtanH5) = N3.frac (-79742752033135422275) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-79742752033135422275 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301513770135359074876069 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082F03AtanDown ^ 2)) * q11EdgeS003G021082F03AtanH5)) = N3.frac (301513770135359074876069) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301513770135359074876069 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301513770135359074876069 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082F03AtanDown ^ 2)) * q11EdgeS003G021082F03AtanH5)) = q11EdgeS003G021082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F03AtanDown ^ 2) 4 1 q11EdgeS003G021082F03AtanH5 q11EdgeS003G021082F03AtanH4 q11EdgeS003G021082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_926ec14b9ef22442 : q11EdgeS003G021082F03AtanH3 = N3.frac (820243318587533952184558244397946387056720208349) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G021082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F03AtanH3_exact : hsum (-q11EdgeS003G021082F03AtanDown ^ 2) 3 3 = q11EdgeS003G021082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G021082F03AtanDown = N3.frac (29617060495) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29617060495 : Int) * (29617060495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877170272364489645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F03AtanDown ^ 2) = (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) := pow_two q11EdgeS003G021082F03AtanDown
  have hBridge8 : (q11EdgeS003G021082F03AtanDown ^ 2) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F03AtanDown ^ 2)) = N3.frac (-877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F03AtanH3 = N3.frac (820243318587533952184558244397946387056720208349) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_926ec14b9ef22442
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F03AtanH4 = N3.frac (301513770135359074876069) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6208e3a9f8f71bfa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-877170272364489645025 : Int) * (301513770135359074876069 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-264478915871277043573496286423258785677406725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F03AtanDown ^ 2)) * q11EdgeS003G021082F03AtanH4) = N3.frac (-264478915871277043573496286423258785677406725) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-264478915871277043573496286423258785677406725 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (820243318587533952184558244397946387056720208349 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082F03AtanDown ^ 2)) * q11EdgeS003G021082F03AtanH4)) = N3.frac (820243318587533952184558244397946387056720208349) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (820243318587533952184558244397946387056720208349 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (820243318587533952184558244397946387056720208349 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082F03AtanDown ^ 2)) * q11EdgeS003G021082F03AtanH4)) = q11EdgeS003G021082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F03AtanDown ^ 2) 3 2 q11EdgeS003G021082F03AtanH4 q11EdgeS003G021082F03AtanH3 q11EdgeS003G021082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0a8d3db01e2bee42 : q11EdgeS003G021082F03AtanH2 = N3.frac (1735642614115369174390193166373509043685864434896724040879906749140853967) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G021082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F03AtanH2_exact : hsum (-q11EdgeS003G021082F03AtanDown ^ 2) 2 4 = q11EdgeS003G021082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G021082F03AtanDown = N3.frac (29617060495) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29617060495 : Int) * (29617060495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877170272364489645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F03AtanDown ^ 2) = (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) := pow_two q11EdgeS003G021082F03AtanDown
  have hBridge8 : (q11EdgeS003G021082F03AtanDown ^ 2) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F03AtanDown ^ 2)) = N3.frac (-877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F03AtanH2 = N3.frac (1735642614115369174390193166373509043685864434896724040879906749140853967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0a8d3db01e2bee42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F03AtanH3 = N3.frac (820243318587533952184558244397946387056720208349) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_926ec14b9ef22442
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-877170272364489645025 : Int) * (820243318587533952184558244397946387056720208349 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-719493055170580008673062184060274066363005218042674204209871051313725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F03AtanDown ^ 2)) * q11EdgeS003G021082F03AtanH3) = N3.frac (-719493055170580008673062184060274066363005218042674204209871051313725) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-719493055170580008673062184060274066363005218042674204209871051313725 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1735642614115369174390193166373509043685864434896724040879906749140853967 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082F03AtanDown ^ 2)) * q11EdgeS003G021082F03AtanH3)) = N3.frac (1735642614115369174390193166373509043685864434896724040879906749140853967) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1735642614115369174390193166373509043685864434896724040879906749140853967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1735642614115369174390193166373509043685864434896724040879906749140853967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082F03AtanDown ^ 2)) * q11EdgeS003G021082F03AtanH3)) = q11EdgeS003G021082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F03AtanDown ^ 2) 2 3 q11EdgeS003G021082F03AtanH3 q11EdgeS003G021082F03AtanH2 q11EdgeS003G021082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_33ff883f77196075 : q11EdgeS003G021082F03AtanH1 = N3.frac (174913195719476956560788737306490931699103695216207137801851587673531617992404145997039670081181) (((63 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G021082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F03AtanH1_exact : hsum (-q11EdgeS003G021082F03AtanDown ^ 2) 1 5 = q11EdgeS003G021082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G021082F03AtanDown = N3.frac (29617060495) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29617060495 : Int) * (29617060495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877170272364489645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F03AtanDown ^ 2) = (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) := pow_two q11EdgeS003G021082F03AtanDown
  have hBridge8 : (q11EdgeS003G021082F03AtanDown ^ 2) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F03AtanDown ^ 2)) = N3.frac (-877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F03AtanH1 = N3.frac (174913195719476956560788737306490931699103695216207137801851587673531617992404145997039670081181) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_33ff883f77196075
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F03AtanH2 = N3.frac (1735642614115369174390193166373509043685864434896724040879906749140853967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0a8d3db01e2bee42
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-877170272364489645025 : Int) * (1735642614115369174390193166373509043685864434896724040879906749140853967 : Int) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (-304490820910198635677887027730140201899410133362034732866669218134843888039024122031438612835 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F03AtanDown ^ 2)) * q11EdgeS003G021082F03AtanH2) = N3.frac (-304490820910198635677887027730140201899410133362034732866669218134843888039024122031438612835) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 312 : Nat) : Int) + (-304490820910198635677887027730140201899410133362034732866669218134843888039024122031438612835 : Int) * 3) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (174913195719476956560788737306490931699103695216207137801851587673531617992404145997039670081181 : Int) * 3 * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082F03AtanDown ^ 2)) * q11EdgeS003G021082F03AtanH2)) = N3.frac (174913195719476956560788737306490931699103695216207137801851587673531617992404145997039670081181) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (174913195719476956560788737306490931699103695216207137801851587673531617992404145997039670081181 : Int) * ((63 * 2 ^ 312 : Nat) : Int) = (174913195719476956560788737306490931699103695216207137801851587673531617992404145997039670081181 : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082F03AtanDown ^ 2)) * q11EdgeS003G021082F03AtanH2)) = q11EdgeS003G021082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F03AtanDown ^ 2) 1 4 q11EdgeS003G021082F03AtanH2 q11EdgeS003G021082F03AtanH1 q11EdgeS003G021082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9085eb2dd98a6aeb : q11EdgeS003G021082F03AtanH0 = N3.frac (158715460328333143297606949937165870432462611673704287625313506236371258462142897741514005250775280799832359281294307587) (((63 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G021082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F03AtanH0_exact : hsum (-q11EdgeS003G021082F03AtanDown ^ 2) 0 6 = q11EdgeS003G021082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G021082F03AtanDown = N3.frac (29617060495) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29617060495 : Int) * (29617060495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877170272364489645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F03AtanDown ^ 2) = (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) := pow_two q11EdgeS003G021082F03AtanDown
  have hBridge8 : (q11EdgeS003G021082F03AtanDown ^ 2) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F03AtanDown ^ 2)) = N3.frac (-877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F03AtanH0 = N3.frac (158715460328333143297606949937165870432462611673704287625313506236371258462142897741514005250775280799832359281294307587) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9085eb2dd98a6aeb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F03AtanH1 = N3.frac (174913195719476956560788737306490931699103695216207137801851587673531617992404145997039670081181) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_33ff883f77196075
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-877170272364489645025 : Int) * (174913195719476956560788737306490931699103695216207137801851587673531617992404145997039670081181 : Int) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (-153428655529396886302139746613180429618897064812393339854012769547491720533855443708316288920699063899964775622774525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F03AtanDown ^ 2)) * q11EdgeS003G021082F03AtanH1) = N3.frac (-153428655529396886302139746613180429618897064812393339854012769547491720533855443708316288920699063899964775622774525) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 390 : Nat) : Int) + (-153428655529396886302139746613180429618897064812393339854012769547491720533855443708316288920699063899964775622774525 : Int) * 1) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (158715460328333143297606949937165870432462611673704287625313506236371258462142897741514005250775280799832359281294307587 : Int) * 1 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082F03AtanDown ^ 2)) * q11EdgeS003G021082F03AtanH1)) = N3.frac (158715460328333143297606949937165870432462611673704287625313506236371258462142897741514005250775280799832359281294307587) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (158715460328333143297606949937165870432462611673704287625313506236371258462142897741514005250775280799832359281294307587 : Int) * ((63 * 2 ^ 390 : Nat) : Int) = (158715460328333143297606949937165870432462611673704287625313506236371258462142897741514005250775280799832359281294307587 : Int) * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082F03AtanDown ^ 2)) * q11EdgeS003G021082F03AtanH1)) = q11EdgeS003G021082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F03AtanDown ^ 2) 0 5 q11EdgeS003G021082F03AtanH1 q11EdgeS003G021082F03AtanH0 q11EdgeS003G021082F03AtanH1_exact hBridge33
theorem q11EdgeS003G021082F03AtanP0_exact : (q11EdgeS003G021082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G021082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G021082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ea5396a894ef92bc : q11EdgeS003G021082F03AtanP1 = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G021082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F03AtanP1_exact : (q11EdgeS003G021082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G021082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G021082F03AtanP1 = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ea5396a894ef92bc
  have hBridge2 : q11EdgeS003G021082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082F03AtanDown = N3.frac (29617060495) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29617060495 : Int) * (29617060495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877170272364489645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F03AtanDown ^ 2) = (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) := pow_two q11EdgeS003G021082F03AtanDown
  have hBridge10 : (q11EdgeS003G021082F03AtanDown ^ 2) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (877170272364489645025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877170272364489645025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F03AtanP0 * (q11EdgeS003G021082F03AtanDown ^ 2)) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (877170272364489645025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (877170272364489645025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F03AtanP0 * (q11EdgeS003G021082F03AtanDown ^ 2)) = q11EdgeS003G021082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F03AtanDown ^ 2) 0 q11EdgeS003G021082F03AtanP0 q11EdgeS003G021082F03AtanP1 q11EdgeS003G021082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fc39ae48f8a0510f : q11EdgeS003G021082F03AtanP2 = N3.frac (769427686719992946268378094930450507250625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G021082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F03AtanP2_exact : (q11EdgeS003G021082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G021082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G021082F03AtanP2 = N3.frac (769427686719992946268378094930450507250625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fc39ae48f8a0510f
  have hBridge2 : q11EdgeS003G021082F03AtanP1 = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ea5396a894ef92bc
  have hBridge3 : q11EdgeS003G021082F03AtanDown = N3.frac (29617060495) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29617060495 : Int) * (29617060495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877170272364489645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F03AtanDown ^ 2) = (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) := pow_two q11EdgeS003G021082F03AtanDown
  have hBridge10 : (q11EdgeS003G021082F03AtanDown ^ 2) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (877170272364489645025 : Int) * (877170272364489645025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (769427686719992946268378094930450507250625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F03AtanP1 * (q11EdgeS003G021082F03AtanDown ^ 2)) = N3.frac (769427686719992946268378094930450507250625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (769427686719992946268378094930450507250625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (769427686719992946268378094930450507250625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F03AtanP1 * (q11EdgeS003G021082F03AtanDown ^ 2)) = q11EdgeS003G021082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F03AtanDown ^ 2) 1 q11EdgeS003G021082F03AtanP1 q11EdgeS003G021082F03AtanP2 q11EdgeS003G021082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3f45c65d93291673 : q11EdgeS003G021082F03AtanP3 = N3.frac (674919093524955424921291734084850122731254360871111494959390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G021082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F03AtanP3_exact : (q11EdgeS003G021082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G021082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G021082F03AtanP3 = N3.frac (674919093524955424921291734084850122731254360871111494959390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3f45c65d93291673
  have hBridge2 : q11EdgeS003G021082F03AtanP2 = N3.frac (769427686719992946268378094930450507250625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fc39ae48f8a0510f
  have hBridge3 : q11EdgeS003G021082F03AtanDown = N3.frac (29617060495) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29617060495 : Int) * (29617060495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877170272364489645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F03AtanDown ^ 2) = (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) := pow_two q11EdgeS003G021082F03AtanDown
  have hBridge10 : (q11EdgeS003G021082F03AtanDown ^ 2) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (769427686719992946268378094930450507250625 : Int) * (877170272364489645025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (674919093524955424921291734084850122731254360871111494959390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F03AtanP2 * (q11EdgeS003G021082F03AtanDown ^ 2)) = N3.frac (674919093524955424921291734084850122731254360871111494959390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (674919093524955424921291734084850122731254360871111494959390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (674919093524955424921291734084850122731254360871111494959390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F03AtanP2 * (q11EdgeS003G021082F03AtanDown ^ 2)) = q11EdgeS003G021082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F03AtanDown ^ 2) 2 q11EdgeS003G021082F03AtanP2 q11EdgeS003G021082F03AtanP3 q11EdgeS003G021082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c18134136520547d : q11EdgeS003G021082F03AtanP4 = N3.frac (592018965091279609685590827787069315956461485091141612442749982060445365696562890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G021082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F03AtanP4_exact : (q11EdgeS003G021082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G021082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G021082F03AtanP4 = N3.frac (592018965091279609685590827787069315956461485091141612442749982060445365696562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c18134136520547d
  have hBridge2 : q11EdgeS003G021082F03AtanP3 = N3.frac (674919093524955424921291734084850122731254360871111494959390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3f45c65d93291673
  have hBridge3 : q11EdgeS003G021082F03AtanDown = N3.frac (29617060495) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29617060495 : Int) * (29617060495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877170272364489645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F03AtanDown ^ 2) = (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) := pow_two q11EdgeS003G021082F03AtanDown
  have hBridge10 : (q11EdgeS003G021082F03AtanDown ^ 2) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (674919093524955424921291734084850122731254360871111494959390625 : Int) * (877170272364489645025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (592018965091279609685590827787069315956461485091141612442749982060445365696562890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F03AtanP3 * (q11EdgeS003G021082F03AtanDown ^ 2)) = N3.frac (592018965091279609685590827787069315956461485091141612442749982060445365696562890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (592018965091279609685590827787069315956461485091141612442749982060445365696562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (592018965091279609685590827787069315956461485091141612442749982060445365696562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F03AtanP3 * (q11EdgeS003G021082F03AtanDown ^ 2)) = q11EdgeS003G021082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F03AtanDown ^ 2) 3 q11EdgeS003G021082F03AtanP3 q11EdgeS003G021082F03AtanP4 q11EdgeS003G021082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dadf5a7b1b719a26 : q11EdgeS003G021082F03AtanP5 = N3.frac (519301436854061022490151912548010302637888062292960848032880122283220045965230389670784019866494150390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G021082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F03AtanP5_exact : (q11EdgeS003G021082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G021082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G021082F03AtanP5 = N3.frac (519301436854061022490151912548010302637888062292960848032880122283220045965230389670784019866494150390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dadf5a7b1b719a26
  have hBridge2 : q11EdgeS003G021082F03AtanP4 = N3.frac (592018965091279609685590827787069315956461485091141612442749982060445365696562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c18134136520547d
  have hBridge3 : q11EdgeS003G021082F03AtanDown = N3.frac (29617060495) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29617060495 : Int) * (29617060495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877170272364489645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F03AtanDown ^ 2) = (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) := pow_two q11EdgeS003G021082F03AtanDown
  have hBridge10 : (q11EdgeS003G021082F03AtanDown ^ 2) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (592018965091279609685590827787069315956461485091141612442749982060445365696562890625 : Int) * (877170272364489645025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (519301436854061022490151912548010302637888062292960848032880122283220045965230389670784019866494150390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F03AtanP4 * (q11EdgeS003G021082F03AtanDown ^ 2)) = N3.frac (519301436854061022490151912548010302637888062292960848032880122283220045965230389670784019866494150390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (519301436854061022490151912548010302637888062292960848032880122283220045965230389670784019866494150390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (519301436854061022490151912548010302637888062292960848032880122283220045965230389670784019866494150390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F03AtanP4 * (q11EdgeS003G021082F03AtanDown ^ 2)) = q11EdgeS003G021082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F03AtanDown ^ 2) 4 q11EdgeS003G021082F03AtanP4 q11EdgeS003G021082F03AtanP5 q11EdgeS003G021082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3d589db41a7082f3 : q11EdgeS003G021082F03AtanP6 = N3.frac (455515782804547527782193825268182422386627707585596051695198508862292834054563110518018617382992571599134438267117871337890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G021082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F03AtanP6_exact : (q11EdgeS003G021082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G021082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G021082F03AtanP6 = N3.frac (455515782804547527782193825268182422386627707585596051695198508862292834054563110518018617382992571599134438267117871337890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3d589db41a7082f3
  have hBridge2 : q11EdgeS003G021082F03AtanP5 = N3.frac (519301436854061022490151912548010302637888062292960848032880122283220045965230389670784019866494150390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dadf5a7b1b719a26
  have hBridge3 : q11EdgeS003G021082F03AtanDown = N3.frac (29617060495) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29617060495 : Int) * (29617060495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (877170272364489645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F03AtanDown ^ 2) = (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanDown) := pow_two q11EdgeS003G021082F03AtanDown
  have hBridge10 : (q11EdgeS003G021082F03AtanDown ^ 2) = N3.frac (877170272364489645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (519301436854061022490151912548010302637888062292960848032880122283220045965230389670784019866494150390625 : Int) * (877170272364489645025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (455515782804547527782193825268182422386627707585596051695198508862292834054563110518018617382992571599134438267117871337890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F03AtanP5 * (q11EdgeS003G021082F03AtanDown ^ 2)) = N3.frac (455515782804547527782193825268182422386627707585596051695198508862292834054563110518018617382992571599134438267117871337890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (455515782804547527782193825268182422386627707585596051695198508862292834054563110518018617382992571599134438267117871337890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (455515782804547527782193825268182422386627707585596051695198508862292834054563110518018617382992571599134438267117871337890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F03AtanP5 * (q11EdgeS003G021082F03AtanDown ^ 2)) = q11EdgeS003G021082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F03AtanDown ^ 2) 5 q11EdgeS003G021082F03AtanP5 q11EdgeS003G021082F03AtanP6 q11EdgeS003G021082F03AtanP5_exact hBridge19
def q11EdgeS003G021082F03AtanSeries : QI := ⟨((18469034798174357530713330063259927156951556014219245556823685495403797473433548062576684570450582600521812033887592838059725789562875727865204875408775055 : Rat) / (819 * 2 ^ 507)), ((18469034798486457871051563051814176735073645702255362648275622124294325761929409421704825668501491893365992407081170112544807892815234795486876487428532337 : Rat) / (819 * 2 ^ 507))⟩
def q11EdgeS003G021082F03AtanShifted : QI := ⟨((18469034798174357530713330063259927156951556014219245556823685495403797473433548062576684570450582600521812033887592838059725789562875727865204875408775055 : Rat) / (819 * 2 ^ 507)), ((18469034798486457871051563051814176735073645702255362648275622124294325761929409421704825668501491893365992407081170112544807892815234795486876487428532337 : Rat) / (819 * 2 ^ 507))⟩
def q11EdgeS003G021082F03AtanPositive : QI := ⟨((49644401721109357118532985125139288996680213734381972310224363433325961789998662423472404829004935794774518021475683740538040441484657926332845898236461726047621115350111 : Rat) / (78105926513671875 * 2 ^ 507)), ((49644401721139121326568836928879703740171215168662870543931582721555375883831767831438008713585012346930183917394255517643113499384577527243210328588753650488275171996577 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS003G021082F03AtanValue : QI := ⟨((833965955461 : Rat) / 549755813888), ((416982977731 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_37c186133d9fea15 : q11EdgeS003G021082F03AtanSeries.lo = N3.frac (18469034798174357530713330063259927156951556014219245556823685495403797473433548062576684570450582600521812033887592838059725789562875727865204875408775055) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ef37ae2c1da1cf8 : q11EdgeS003G021082F03AtanSeries.hi = N3.frac (18469034798486457871051563051814176735073645702255362648275622124294325761929409421704825668501491893365992407081170112544807892815234795486876487428532337) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F03AtanSeries_exact : atser q11EdgeS003G021082F03AtanRatio = q11EdgeS003G021082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G021082F03AtanRatio q11EdgeS003G021082F03AtanDown q11EdgeS003G021082F03AtanUp q11EdgeS003G021082F03AtanH0 q11EdgeS003G021082F03AtanP6 q11EdgeS003G021082F03AtanSeries
    q11EdgeS003G021082F03AtanDown_exact q11EdgeS003G021082F03AtanUp_exact q11EdgeS003G021082F03AtanH0_exact q11EdgeS003G021082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F03AtanDown = N3.frac (29617060495) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G021082F03AtanUp = N3.frac (59234120991) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G021082F03AtanH0 = N3.frac (158715460328333143297606949937165870432462611673704287625313506236371258462142897741514005250775280799832359281294307587) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9085eb2dd98a6aeb
  have hBridge7 : q11EdgeS003G021082F03AtanP6 = N3.frac (455515782804547527782193825268182422386627707585596051695198508862292834054563110518018617382992571599134438267117871337890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3d589db41a7082f3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (29617060495 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29617060495 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G021082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (29617060495 : Int) * (158715460328333143297606949937165870432462611673704287625313506236371258462142897741514005250775280799832359281294307587 : Int) * (((63 * 2 ^ 429 : Nat) : Int) : Int) = (4700685390036015267558728825021478033447576981765793087339790007543167331152566869745019166401959137099246970692668229703316475565 : Int) * 549755813888 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanH0) = N3.frac (4700685390036015267558728825021478033447576981765793087339790007543167331152566869745019166401959137099246970692668229703316475565) (((63 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29617060495 : Int) * (455515782804547527782193825268182422386627707585596051695198508862292834054563110518018617382992571599134438267117871337890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (13491038495749564891427927706783218402520395094605768653689841538008320490598991775007528178568349577187183547795072964709933226318359375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanP6) = N3.frac (13491038495749564891427927706783218402520395094605768653689841538008320490598991775007528178568349577187183547795072964709933226318359375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13491038495749564891427927706783218402520395094605768653689841538008320490598991775007528178568349577187183547795072964709933226318359375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (13491038495749564891427927706783218402520395094605768653689841538008320490598991775007528178568349577187183547795072964709933226318359375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanP6) / (13 : Rat)) = N3.frac (13491038495749564891427927706783218402520395094605768653689841538008320490598991775007528178568349577187183547795072964709933226318359375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((4700685390036015267558728825021478033447576981765793087339790007543167331152566869745019166401959137099246970692668229703316475565 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (13491038495749564891427927706783218402520395094605768653689841538008320490598991775007528178568349577187183547795072964709933226318359375 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (18469034798174357530713330063259927156951556014219245556823685495403797473433548062576684570450582600521812033887592838059725789562875727865204875408775055 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanH0) - ((q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanP6) / (13 : Rat))) = N3.frac (18469034798174357530713330063259927156951556014219245556823685495403797473433548062576684570450582600521812033887592838059725789562875727865204875408775055) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((4700685390036015267558728825021478033447576981765793087339790007543167331152566869745019166401959137099246970692668229703316475565 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (13491038495749564891427927706783218402520395094605768653689841538008320490598991775007528178568349577187183547795072964709933226318359375 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (18469034798174359230584180527705103476870447068904764274393467415730647838353581851625066385923546251470362533499639563644852811742069281316791391522056305 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanH0) + ((q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanP6) / (13 : Rat))) = N3.frac (18469034798174359230584180527705103476870447068904764274393467415730647838353581851625066385923546251470362533499639563644852811742069281316791391522056305) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((59234120991 : Int) * 549755813888 - (29617060495 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G021082F03AtanUp - q11EdgeS003G021082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((18469034798174359230584180527705103476870447068904764274393467415730647838353581851625066385923546251470362533499639563644852811742069281316791391522056305 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 507 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (18469034798486457871051563051814176735073645702255362648275622124294325761929409421704825668501491893365992407081170112544807892815234795486876487428532337 : Int) * ((819 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanH0) + ((q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G021082F03AtanUp - q11EdgeS003G021082F03AtanDown)) = N3.frac (18469034798486457871051563051814176735073645702255362648275622124294325761929409421704825668501491893365992407081170112544807892815234795486876487428532337) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G021082F03AtanSeries.lo = N3.frac (18469034798174357530713330063259927156951556014219245556823685495403797473433548062576684570450582600521812033887592838059725789562875727865204875408775055) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_37c186133d9fea15
  have hBridge52 : q11EdgeS003G021082F03AtanSeries.hi = N3.frac (18469034798486457871051563051814176735073645702255362648275622124294325761929409421704825668501491893365992407081170112544807892815234795486876487428532337) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ef37ae2c1da1cf8
  have hInt53 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (18469034798174357530713330063259927156951556014219245556823685495403797473433548062576684570450582600521812033887592838059725789562875727865204875408775055 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (18469034798174357530713330063259927156951556014219245556823685495403797473433548062576684570450582600521812033887592838059725789562875727865204875408775055 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanH0) - ((q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanP6) / (13 : Rat))) = q11EdgeS003G021082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (18469034798486457871051563051814176735073645702255362648275622124294325761929409421704825668501491893365992407081170112544807892815234795486876487428532337 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (18469034798486457871051563051814176735073645702255362648275622124294325761929409421704825668501491893365992407081170112544807892815234795486876487428532337 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanH0) + ((q11EdgeS003G021082F03AtanDown * q11EdgeS003G021082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G021082F03AtanUp - q11EdgeS003G021082F03AtanDown)) = q11EdgeS003G021082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4c90ede2ccab0607 : q11EdgeS003G021082F03AtanShifted.lo = N3.frac (18469034798174357530713330063259927156951556014219245556823685495403797473433548062576684570450582600521812033887592838059725789562875727865204875408775055) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b384679f9c37fd5b : q11EdgeS003G021082F03AtanShifted.hi = N3.frac (18469034798486457871051563051814176735073645702255362648275622124294325761929409421704825668501491893365992407081170112544807892815234795486876487428532337) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F03AtanShifted_exact : atanS q11EdgeS003G021082F03AtanReduced = q11EdgeS003G021082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G021082F03AtanReduced q11EdgeS003G021082F03AtanRatio q11EdgeS003G021082F03AtanIndex q11EdgeS003G021082F03AtanSeries q11EdgeS003G021082F03AtanShifted
    q11EdgeS003G021082F03AtanIndex_exact q11EdgeS003G021082F03AtanRatio_exact q11EdgeS003G021082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F03AtanSeries.lo = N3.frac (18469034798174357530713330063259927156951556014219245556823685495403797473433548062576684570450582600521812033887592838059725789562875727865204875408775055) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_37c186133d9fea15
  have hBridge5 : q11EdgeS003G021082F03AtanSeries.hi = N3.frac (18469034798486457871051563051814176735073645702255362648275622124294325761929409421704825668501491893365992407081170112544807892815234795486876487428532337) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ef37ae2c1da1cf8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (18469034798174357530713330063259927156951556014219245556823685495403797473433548062576684570450582600521812033887592838059725789562875727865204875408775055 : Int) * 1) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (18469034798174357530713330063259927156951556014219245556823685495403797473433548062576684570450582600521812033887592838059725789562875727865204875408775055 : Int) * 1 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G021082F03AtanSeries.lo) = N3.frac (18469034798174357530713330063259927156951556014219245556823685495403797473433548062576684570450582600521812033887592838059725789562875727865204875408775055) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (18469034798486457871051563051814176735073645702255362648275622124294325761929409421704825668501491893365992407081170112544807892815234795486876487428532337 : Int) * 1) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (18469034798486457871051563051814176735073645702255362648275622124294325761929409421704825668501491893365992407081170112544807892815234795486876487428532337 : Int) * 1 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G021082F03AtanSeries.hi) = N3.frac (18469034798486457871051563051814176735073645702255362648275622124294325761929409421704825668501491893365992407081170112544807892815234795486876487428532337) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G021082F03AtanShifted.lo = N3.frac (18469034798174357530713330063259927156951556014219245556823685495403797473433548062576684570450582600521812033887592838059725789562875727865204875408775055) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c90ede2ccab0607
  have hBridge17 : q11EdgeS003G021082F03AtanShifted.hi = N3.frac (18469034798486457871051563051814176735073645702255362648275622124294325761929409421704825668501491893365992407081170112544807892815234795486876487428532337) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b384679f9c37fd5b
  have hInt18 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (18469034798174357530713330063259927156951556014219245556823685495403797473433548062576684570450582600521812033887592838059725789562875727865204875408775055 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (18469034798174357530713330063259927156951556014219245556823685495403797473433548062576684570450582600521812033887592838059725789562875727865204875408775055 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G021082F03AtanSeries.lo) = q11EdgeS003G021082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (18469034798486457871051563051814176735073645702255362648275622124294325761929409421704825668501491893365992407081170112544807892815234795486876487428532337 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (18469034798486457871051563051814176735073645702255362648275622124294325761929409421704825668501491893365992407081170112544807892815234795486876487428532337 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G021082F03AtanSeries.hi) = q11EdgeS003G021082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G021082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cb710e3aeaf57f3f : q11EdgeS003G021082F03AtanPositive.lo = N3.frac (49644401721109357118532985125139288996680213734381972310224363433325961789998662423472404829004935794774518021475683740538040441484657926332845898236461726047621115350111) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2c5f76861621d4b : q11EdgeS003G021082F03AtanPositive.hi = N3.frac (49644401721139121326568836928879703740171215168662870543931582721555375883831767831438008713585012346930183917394255517643113499384577527243210328588753650488275171996577) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F03AtanPositive_exact : atanP q11EdgeS003G021082F03AtanMagnitude = q11EdgeS003G021082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G021082F03AtanMagnitude q11EdgeS003G021082F03AtanReduced q11EdgeS003G021082F03AtanShifted q11EdgeS003G021082F03AtanPositive
    q11EdgeS003G021082F03AtanReduced_exact q11EdgeS003G021082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F03AtanMagnitude = N3.frac (29862658030253962379421) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (1 : Int) * 1608794535850000000000 < (29862658030253962379421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28253863494403962379420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G021082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G021082F03AtanShifted.lo = N3.frac (18469034798174357530713330063259927156951556014219245556823685495403797473433548062576684570450582600521812033887592838059725789562875727865204875408775055) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c90ede2ccab0607
  have hBridge24 : q11EdgeS003G021082F03AtanShifted.hi = N3.frac (18469034798486457871051563051814176735073645702255362648275622124294325761929409421704825668501491893365992407081170112544807892815234795486876487428532337) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b384679f9c37fd5b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 507 : Nat) : Int) - (18469034798486457871051563051814176735073645702255362648275622124294325761929409421704825668501491893365992407081170112544807892815234795486876487428532337 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (49644401721109357118532985125139288996680213734381972310224363433325961789998662423472404829004935794774518021475683740538040441484657926332845898236461726047621115350111 : Int) * 100000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082F03AtanShifted.hi) = N3.frac (49644401721109357118532985125139288996680213734381972310224363433325961789998662423472404829004935794774518021475683740538040441484657926332845898236461726047621115350111) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 507 : Nat) : Int) - (18469034798174357530713330063259927156951556014219245556823685495403797473433548062576684570450582600521812033887592838059725789562875727865204875408775055 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (49644401721139121326568836928879703740171215168662870543931582721555375883831767831438008713585012346930183917394255517643113499384577527243210328588753650488275171996577 : Int) * 200000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082F03AtanShifted.lo) = N3.frac (49644401721139121326568836928879703740171215168662870543931582721555375883831767831438008713585012346930183917394255517643113499384577527243210328588753650488275171996577) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G021082F03AtanPositive.lo = N3.frac (49644401721109357118532985125139288996680213734381972310224363433325961789998662423472404829004935794774518021475683740538040441484657926332845898236461726047621115350111) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cb710e3aeaf57f3f
  have hBridge46 : q11EdgeS003G021082F03AtanPositive.hi = N3.frac (49644401721139121326568836928879703740171215168662870543931582721555375883831767831438008713585012346930183917394255517643113499384577527243210328588753650488275171996577) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2c5f76861621d4b
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (49644401721109357118532985125139288996680213734381972310224363433325961789998662423472404829004935794774518021475683740538040441484657926332845898236461726047621115350111 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (49644401721109357118532985125139288996680213734381972310224363433325961789998662423472404829004935794774518021475683740538040441484657926332845898236461726047621115350111 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082F03AtanShifted.hi) = q11EdgeS003G021082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (49644401721139121326568836928879703740171215168662870543931582721555375883831767831438008713585012346930183917394255517643113499384577527243210328588753650488275171996577 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (49644401721139121326568836928879703740171215168662870543931582721555375883831767831438008713585012346930183917394255517643113499384577527243210328588753650488275171996577 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082F03AtanShifted.lo) = q11EdgeS003G021082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G021082F03AtanValue_exact : atanI q11EdgeS003G021082F03AtanArgument = q11EdgeS003G021082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G021082F03AtanArgument q11EdgeS003G021082F03AtanMagnitude q11EdgeS003G021082F03AtanPositive q11EdgeS003G021082F03AtanValue
    q11EdgeS003G021082F03AtanMagnitude_exact q11EdgeS003G021082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F03AtanArgument = N3.frac (29862658030253962379421) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (0 : Int) * 1608794535850000000000 ≤ (29862658030253962379421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29862658030253962379421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G021082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082F03AtanPositive.lo = N3.frac (49644401721109357118532985125139288996680213734381972310224363433325961789998662423472404829004935794774518021475683740538040441484657926332845898236461726047621115350111) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cb710e3aeaf57f3f
  have hBridge10 : q11EdgeS003G021082F03AtanPositive.hi = N3.frac (49644401721139121326568836928879703740171215168662870543931582721555375883831767831438008713585012346930183917394255517643113499384577527243210328588753650488275171996577) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2c5f76861621d4b
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1667931910922 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (49644401721109357118532985125139288996680213734381972310224363433325961789998662423472404829004935794774518021475683740538040441484657926332845898236461726047621115350111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23077044924882772812705803023378822046678125872719239499678510574899282528105582796939778928758488736435762873580639423190925834578229423236910103512071431109205752283136 rfl
  have hInt13 : (49644401721109357118532985125139288996680213734381972310224363433325961789998662423472404829004935794774518021475683740538040441484657926332845898236461726047621115350111 : Int) * 1099511627776 < ((1667931910922 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9648869477789836947313757055988898969745578176466186069008203664245414484289784151905414010876710295626934810751290485946634384062885529285991069531128568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS003G021082F03AtanPositive.lo) = N3.frac (1667931910922) 1099511627776 := root129_rdn_cert (1667931910922 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1667931910924 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (49644401721139121326568836928879703740171215168662870543931582721555375883831767831438008713585012346930183917394255517643113499384577527243210328588753650488275171996577 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23077223349173079550015342917151588844795526790361764534699003568948315904959899601563382068489260667011314583140636392995862112420200756733483904552011564562749170122751 rfl
  have hInt17 : (49644401721139121326568836928879703740171215168662870543931582721555375883831767831438008713585012346930183917394255517643113499384577527243210328588753650488275171996577 : Int) * 1099511627776 ≤ (1667931910924 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9648691053499530210004217162216132171628177258823661033987710670196381107435467347281810871145938365051383101191293516141698106220914195789417268491188435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS003G021082F03AtanPositive.hi) = N3.frac (1667931910924) 1099511627776 := root129_rup_cert (1667931910924 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G021082F03AtanValue.lo = N3.frac (833965955461) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G021082F03AtanValue.hi = N3.frac (416982977731) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1667931910922 : Int) * 549755813888 = (833965955461 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G021082F03AtanPositive.lo) = q11EdgeS003G021082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1667931910924 : Int) * 274877906944 = (416982977731 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G021082F03AtanPositive.hi) = q11EdgeS003G021082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G021082F03 : EV := ⟨⟨((5478891250701 : Rat) / 1099511627776), ((1369722812677 : Rat) / 274877906944)⟩, ⟨((15196198469 : Rat) / 8589934592), ((1945113404033 : Rat) / 1099511627776)⟩, ⟨((833965955461 : Rat) / 549755813888), ((416982977731 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G021082F03AtU_exact : edge q11EdgeS003G021082F03U q11EdgeS003G021082Y = q11EdgeS003G021082F03 := by
  refine q11Edge082_exact q11EdgeS003G021082F03U q11EdgeS003G021082Y q11EdgeS003G021082F03LogArgument q11EdgeS003G021082F03AtanArgument q11EdgeS003G021082F03LogValue q11EdgeS003G021082F03AtanValue q11EdgeS003G021082F03
    q11EdgeS003G021082F03LogArgument_exact q11EdgeS003G021082F03AtanArgument_exact q11EdgeS003G021082F03LogValue_exact q11EdgeS003G021082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F03U = N3.frac (29862658030253962379421) (5098709782749406645000) := rfl
  have hBridge5 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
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
  have hInt17 : 0 < (5098709782749406645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5098709782749406644999 rfl
  have hInt18 : (0 : Int) * 5098709782749406645000 ≤ (29862658030253962379421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29862658030253962379421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G021082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1019741956549881329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019741956549881328 rfl
  have hInt22 : (0 : Int) * 1019741956549881329 ≤ (321758907170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321758907170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G021082F03LogValue.lo = N3.frac (15196198469) (4294967296) := rfl
  have hBridge25 : q11EdgeS003G021082F03LogValue.hi = N3.frac (1945113404033) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (15196198469 : Int) * (8589934592 : Int) = (15196198469 : Int) * 2 * 4294967296 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F03LogValue.lo) = N3.frac (15196198469) (8589934592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1945113404033 : Int) * (1099511627776 : Int) = (1945113404033 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F03LogValue.hi) = N3.frac (1945113404033) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G021082F03AtanValue.lo = N3.frac (833965955461) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G021082F03AtanValue.hi = N3.frac (416982977731) (274877906944) := rfl
  have hInt38 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((15196198469 : Int) * 1 - (1 : Int) * 8589934592) * (8589934592 : Int) = (6606263877 : Int) * 8589934592 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F03LogValue.lo) - (1 : Rat)) = N3.frac (6606263877) (8589934592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43797583537407933007360163840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29862658030253962379421 : Int) * (6606263877 : Int) * (43797583537407933007360163840000 : Int) = (197280599016470724803285920475217 : Int) * 5098709782749406645000 * 8589934592 := rfl
  have hBridge47 : (q11EdgeS003G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F03LogValue.lo) - (1 : Rat))) = N3.frac (197280599016470724803285920475217) (43797583537407933007360163840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4379758353740793300736016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (321758907170000000 : Int) * (833965955461 : Int) * (4379758353740793300736016384 : Int) = (2096374800360283230901328125 : Int) * 1019741956549881329 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G021082Y * q11EdgeS003G021082F03AtanValue.lo) = N3.frac (2096374800360283230901328125) (4379758353740793300736016384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43797583537407933007360163840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4379758353740793300736016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43797583537407933007360163840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((197280599016470724803285920475217 : Int) * 4379758353740793300736016384 + (2096374800360283230901328125 : Int) * 43797583537407933007360163840000) * (43797583537407933007360163840000 : Int) = (218244347020073557112299201725217 : Int) * 43797583537407933007360163840000 * 4379758353740793300736016384 := rfl
  have hBridge57 : ((q11EdgeS003G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F03AtanValue.lo)) = N3.frac (218244347020073557112299201725217) (43797583537407933007360163840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1945113404033 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (845601776257 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F03LogValue.hi) - (1 : Rat)) = N3.frac (845601776257) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29862658030253962379421 : Int) * (845601776257 : Int) * (5606090692788215424942100971520000 : Int) = (25251916674138115432850851783207197 : Int) * 5098709782749406645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F03LogValue.hi) - (1 : Rat))) = N3.frac (25251916674138115432850851783207197) (5606090692788215424942100971520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2189879176870396650368008192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (321758907170000000 : Int) * (416982977731 : Int) * (2189879176870396650368008192 : Int) = (1048187400181398486181796875 : Int) * 1019741956549881329 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G021082Y * q11EdgeS003G021082F03AtanValue.hi) = N3.frac (1048187400181398486181796875) (2189879176870396650368008192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2189879176870396650368008192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((25251916674138115432850851783207197 : Int) * 2189879176870396650368008192 + (1048187400181398486181796875 : Int) * 5606090692788215424942100971520000) * (5606090692788215424942100971520000 : Int) = (27935276418602495557476251783207197 : Int) * 5606090692788215424942100971520000 * 2189879176870396650368008192 := rfl
  have hBridge77 : ((q11EdgeS003G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F03AtanValue.hi)) = N3.frac (27935276418602495557476251783207197) (5606090692788215424942100971520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43797583537407933007360163840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5478891250701 : Int) * 43797583537407933007360163840000 ≤ (218244347020073557112299201725217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 813833463849019136856284987392 rfl
  have hInt80 : (218244347020073557112299201725217 : Int) * 1099511627776 < ((5478891250701 : Int)+1) * 43797583537407933007360163840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42983750073558913870503878852607 rfl
  have hBridge81 : (rdn ((q11EdgeS003G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F03AtanValue.lo))) = N3.frac (5478891250701) 1099511627776 := root129_rdn_cert (5478891250701 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5606090692788215424942100971520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5478891250708 : Int)-1) * 5606090692788215424942100971520000 < (27935276418602495557476251783207197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2839742864945089705875248483663871 rfl
  have hInt84 : (27935276418602495557476251783207197 : Int) * 1099511627776 ≤ (5478891250708 : Int) * 5606090692788215424942100971520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2766347827843125719066852487856128 rfl
  have hBridge85 : (rup ((q11EdgeS003G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F03AtanValue.hi))) = N3.frac (5478891250708) 1099511627776 := root129_rup_cert (5478891250708 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G021082F03.g.lo = N3.frac (5478891250701) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5478891250701 : Int) * 1099511627776 = (5478891250701 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F03AtanValue.lo))) = q11EdgeS003G021082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G021082F03.g.hi = N3.frac (1369722812677) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5478891250708 : Int) * 274877906944 = (1369722812677 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F03AtanValue.hi))) = q11EdgeS003G021082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G021082F03.l.lo = N3.frac (15196198469) (8589934592) := rfl
  have hInt97 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (15196198469 : Int) * 8589934592 = (15196198469 : Int) * 8589934592 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F03LogValue.lo) = q11EdgeS003G021082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G021082F03.l.hi = N3.frac (1945113404033) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1945113404033 : Int) * 1099511627776 = (1945113404033 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F03LogValue.hi) = q11EdgeS003G021082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G021082F03.a.lo = N3.frac (833965955461) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (833965955461 : Int) * 549755813888 = (833965955461 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G021082F03AtanValue.lo = q11EdgeS003G021082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G021082F03.a.hi = N3.frac (416982977731) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (416982977731 : Int) * 274877906944 = (416982977731 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G021082F03AtanValue.hi = q11EdgeS003G021082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G021082F03_exact : edge (q11EdgeS003G021082X + frequencyEdge 3) q11EdgeS003G021082Y = q11EdgeS003G021082F03 := by
  rw [q11EdgeS003G021082F03U_exact]
  exact q11EdgeS003G021082F03AtU_exact

end Li2Lean.P0.Q11Data
end
