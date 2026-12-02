/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G031.Coordinates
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
def q11EdgeS002G031082E2U : Rat := ((3124778905014781369 : Rat) / 8058795039989405000)
def q11EdgeS002G031082E2LogArgument : Rat := ((12230859758892886129076660378869514161 : Rat) / 64944177496557835733102512254025000000)
def q11EdgeS002G031082E2AtanArgument : Rat := ((3124778905014781369 : Rat) / 1570546578000000000)
theorem q11EdgeS002G031082E2U_exact : q11EdgeS002G031082X - 2 = q11EdgeS002G031082E2U := by
  have hBridge1 : q11EdgeS002G031082X = N3.frac (19242368984993591369) (8058795039989405000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19242368984993591369 : Int) * 1 - (2 : Int) * 8058795039989405000) * (8058795039989405000 : Int) = (3124778905014781369 : Int) * 8058795039989405000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G031082X - (2 : Rat)) = N3.frac (3124778905014781369) (8058795039989405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G031082E2U = N3.frac (3124778905014781369) (8058795039989405000) := rfl
  have hInt9 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3124778905014781369 : Int) * 8058795039989405000 = (3124778905014781369 : Int) * 8058795039989405000 := rfl
  have hBridge12 : (q11EdgeS002G031082X - (2 : Rat)) = q11EdgeS002G031082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G031082E2LogArgument_exact : q11EdgeS002G031082E2U ^ 2 + q11EdgeS002G031082Y ^ 2 = q11EdgeS002G031082E2LogArgument := by
  have hBridge1 : q11EdgeS002G031082E2U = N3.frac (3124778905014781369) (8058795039989405000) := rfl
  have hInt2 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3124778905014781369 : Int) * (3124778905014781369 : Int) * (64944177496557835733102512254025000000 : Int) = (9764243205225376045076660378869514161 : Int) * 8058795039989405000 * 8058795039989405000 := rfl
  have hBridge6 : (q11EdgeS002G031082E2U * q11EdgeS002G031082E2U) = N3.frac (9764243205225376045076660378869514161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E2U ^ 2) = (q11EdgeS002G031082E2U * q11EdgeS002G031082E2U) := pow_two q11EdgeS002G031082E2U
  have hBridge8 : (q11EdgeS002G031082E2U ^ 2) = N3.frac (9764243205225376045076660378869514161) (64944177496557835733102512254025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt10 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2597767099862313429324100490161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (314109315600000 : Int) * (314109315600000 : Int) * (2597767099862313429324100490161 : Int) = (98664662146700403360000000000 : Int) * 1611759007997881 * 1611759007997881 := rfl
  have hBridge14 : (q11EdgeS002G031082Y * q11EdgeS002G031082Y) = N3.frac (98664662146700403360000000000) (2597767099862313429324100490161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G031082Y ^ 2) = (q11EdgeS002G031082Y * q11EdgeS002G031082Y) := pow_two q11EdgeS002G031082Y
  have hBridge16 : (q11EdgeS002G031082Y ^ 2) = N3.frac (98664662146700403360000000000) (2597767099862313429324100490161) := hBridge15.trans hBridge14
  have hInt17 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2597767099862313429324100490161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9764243205225376045076660378869514161 : Int) * 2597767099862313429324100490161 + (98664662146700403360000000000 : Int) * 64944177496557835733102512254025000000) * (64944177496557835733102512254025000000 : Int) = (12230859758892886129076660378869514161 : Int) * 64944177496557835733102512254025000000 * 2597767099862313429324100490161 := rfl
  have hBridge21 : ((q11EdgeS002G031082E2U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = N3.frac (12230859758892886129076660378869514161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G031082E2LogArgument = N3.frac (12230859758892886129076660378869514161) (64944177496557835733102512254025000000) := rfl
  have hInt23 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12230859758892886129076660378869514161 : Int) * 64944177496557835733102512254025000000 = (12230859758892886129076660378869514161 : Int) * 64944177496557835733102512254025000000 := rfl
  have hBridge26 : ((q11EdgeS002G031082E2U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = q11EdgeS002G031082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G031082E2AtanArgument_exact : q11EdgeS002G031082E2U / q11EdgeS002G031082Y = q11EdgeS002G031082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G031082E2U = N3.frac (3124778905014781369) (8058795039989405000) := rfl
  have hBridge2 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (314109315600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3124778905014781369 : Int) * 1611759007997881 * (1570546578000000000 : Int) = (3124778905014781369 : Int) * 8058795039989405000 * (314109315600000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G031082E2U / q11EdgeS002G031082Y) = N3.frac (3124778905014781369) (1570546578000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G031082E2AtanArgument = N3.frac (3124778905014781369) (1570546578000000000) := rfl
  have hInt10 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3124778905014781369 : Int) * 1570546578000000000 = (3124778905014781369 : Int) * 1570546578000000000 := rfl
  have hBridge13 : (q11EdgeS002G031082E2U / q11EdgeS002G031082Y) = q11EdgeS002G031082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G031082E2LogK : Int := -2
def q11EdgeS002G031082E2LogDown : Rat := ((414139436081 : Rat) / 549755813888)
def q11EdgeS002G031082E2LogUp : Rat := ((828278872163 : Rat) / 1099511627776)
def q11EdgeS002G031082E2LogY : Rat := ((-135616377807 : Rat) / 963895249969)
theorem q11EdgeS002G031082E2LogK_exact : logRed q11EdgeS002G031082E2LogArgument = q11EdgeS002G031082E2LogK := by
  have hBridge1 : q11EdgeS002G031082E2LogArgument = N3.frac (12230859758892886129076660378869514161) (64944177496557835733102512254025000000) := rfl
  have hInt2 : (64944177496557835733102512254025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6547356352152018703762771149158544559 : Int) * 12230859758892886129076660378869514161 + (1233055839977528804375631931672164728 : Int) * 64944177496557835733102512254025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G031082E2LogArgument.num = (12230859758892886129076660378869514161 : Int) ∧ q11EdgeS002G031082E2LogArgument.den = (64944177496557835733102512254025000000 : Nat) := N3.canonical hInt2 (-6547356352152018703762771149158544559) (1233055839977528804375631931672164728) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 123 ≤ 12230859758892886129076660378869514161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (12230859758892886129076660378869514161 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 12230859758892886129076660378869514161 = 123 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64944177496557835733102512254025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64944177496557835733102512254025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64944177496557835733102512254025000000 = 125 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16236044374139458933275628063506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12230859758892886129076660378869514161 : Int) * 4 * (16236044374139458933275628063506250000 : Int) = (12230859758892886129076660378869514161 : Int) * 64944177496557835733102512254025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G031082E2LogArgument / pow2z (-2 : Int)) = N3.frac (12230859758892886129076660378869514161) (16236044374139458933275628063506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (16236044374139458933275628063506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16236044374139458933275628063506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (12230859758892886129076660378869514161 : Int) * 3 ≤ (4 : Int) * 16236044374139458933275628063506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28251598219879177345872531117416457517 rfl
  have hBridge43 : (q11EdgeS002G031082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (16236044374139458933275628063506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16236044374139458933275628063506249999 rfl
  have hInt46 : (2 : Int) * 16236044374139458933275628063506250000 ≤ (12230859758892886129076660378869514161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4220490528399740520678725009596042483 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G031082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (123 : Int) - 125 = -2 := rfl
  have he : (Nat.log2 q11EdgeS002G031082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G031082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12230859758892886129076660378869514161 : Int) - (Nat.log2 64944177496557835733102512254025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS002G031082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS002G031082E2LogDown_exact : rdn (q11EdgeS002G031082E2LogArgument / pow2z q11EdgeS002G031082E2LogK) = q11EdgeS002G031082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G031082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G031082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G031082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G031082E2LogArgument = N3.frac (12230859758892886129076660378869514161) (64944177496557835733102512254025000000) := rfl
  have hInt11 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16236044374139458933275628063506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12230859758892886129076660378869514161 : Int) * 4 * (16236044374139458933275628063506250000 : Int) = (12230859758892886129076660378869514161 : Int) * 64944177496557835733102512254025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G031082E2LogArgument / pow2z q11EdgeS002G031082E2LogK) = N3.frac (12230859758892886129076660378869514161) (16236044374139458933275628063506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (16236044374139458933275628063506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (828278872162 : Int) * 16236044374139458933275628063506250000 ≤ (12230859758892886129076660378869514161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15875914853237672337591528625380435936 rfl
  have hInt19 : (12230859758892886129076660378869514161 : Int) * 1099511627776 < ((828278872162 : Int)+1) * 16236044374139458933275628063506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360129520901786595684099438125814063 rfl
  have hBridge20 : (rdn (q11EdgeS002G031082E2LogArgument / pow2z q11EdgeS002G031082E2LogK)) = N3.frac (828278872162) 1099511627776 := root129_rdn_cert (828278872162 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G031082E2LogDown = N3.frac (414139436081) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (828278872162 : Int) * 549755813888 = (414139436081 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G031082E2LogArgument / pow2z q11EdgeS002G031082E2LogK)) = q11EdgeS002G031082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G031082E2LogUp_exact : rup (q11EdgeS002G031082E2LogArgument / pow2z q11EdgeS002G031082E2LogK) = q11EdgeS002G031082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G031082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G031082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G031082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G031082E2LogArgument = N3.frac (12230859758892886129076660378869514161) (64944177496557835733102512254025000000) := rfl
  have hInt18 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16236044374139458933275628063506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12230859758892886129076660378869514161 : Int) * 4 * (16236044374139458933275628063506250000 : Int) = (12230859758892886129076660378869514161 : Int) * 64944177496557835733102512254025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G031082E2LogArgument / pow2z q11EdgeS002G031082E2LogK) = N3.frac (12230859758892886129076660378869514161) (16236044374139458933275628063506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (16236044374139458933275628063506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((828278872163 : Int)-1) * 16236044374139458933275628063506250000 < (12230859758892886129076660378869514161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15875914853237672337591528625380435935 rfl
  have hInt26 : (12230859758892886129076660378869514161 : Int) * 1099511627776 ≤ (828278872163 : Int) * 16236044374139458933275628063506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360129520901786595684099438125814064 rfl
  have hBridge27 : (rup (q11EdgeS002G031082E2LogArgument / pow2z q11EdgeS002G031082E2LogK)) = N3.frac (828278872163) 1099511627776 := root129_rup_cert (828278872163 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G031082E2LogUp = N3.frac (828278872163) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (828278872163 : Int) * 1099511627776 = (828278872163 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G031082E2LogArgument / pow2z q11EdgeS002G031082E2LogK)) = q11EdgeS002G031082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G031082E2LogY_exact : logCoordinate q11EdgeS002G031082E2LogDown = q11EdgeS002G031082E2LogY := by
  have hBridge1 : q11EdgeS002G031082E2LogDown = N3.frac (414139436081) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((414139436081 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-135616377807 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G031082E2LogDown - (1 : Rat)) = N3.frac (-135616377807) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((414139436081 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (963895249969 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G031082E2LogDown + (1 : Rat)) = N3.frac (963895249969) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-135616377807 : Int) * 549755813888 * (963895249969 : Int) = (-135616377807 : Int) * 549755813888 * (963895249969 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G031082E2LogDown - (1 : Rat)) / (q11EdgeS002G031082E2LogDown + (1 : Rat))) = N3.frac (-135616377807) (963895249969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G031082E2LogDown = ((q11EdgeS002G031082E2LogDown - (1 : Rat)) / (q11EdgeS002G031082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G031082E2LogDown = N3.frac (-135616377807) (963895249969) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G031082E2LogY = N3.frac (-135616377807) (963895249969) := rfl
  have hInt23 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-135616377807 : Int) * 963895249969 = (-135616377807 : Int) * 963895249969 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G031082E2LogDown = q11EdgeS002G031082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G031082E2LogH0 : Rat := ((268317929839065975532778766622848302131232346173767203831725762620423114639655151075150612243306862982088932716130868077452 : Rat) / 266537997439241980272432738692028030392163818561639768709306642193121059880917560452930149189725258007942105974408900108385)
def q11EdgeS002G031082E2LogH1 : Rat := ((290335727839136078698530191065887506156883205171974065348185012283372154949469402482793566675926049 : Rat) / 860638371121693909791308039952167164455163349289859749948268602286127562791834752120171274938244355)
def q11EdgeS002G031082E2LogH2 : Rat := ((62641511180213520380579581346836184122408732948544758441582513527349538912 : Rat) / 308773321862484640387797226835319035522165277276884934606430903179536417185)
def q11EdgeS002G031082E2LogH3 : Rat := ((9643936044075676345301001201528144267642723457655 : Rat) / 66467613455160968368338081779401332399630104111117)
def q11EdgeS002G031082E2LogH4 : Rat := ((10385560799406229598673812 : Rat) / 91980311238367298455595139)
def q11EdgeS002G031082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082E2LogP1 : Rat := ((18391801929490962129249 : Rat) / 929094052912800994500961)
def q11EdgeS002G031082E2LogP2 : Rat := ((338258378213627477512816454854998711781304001 : Rat) / 863215759157934654134260802329887433761429923521)
def q11EdgeS002G031082E2LogP3 : Rat := ((6221181093095877468611697895972891955994435802814519002960722825249 : Rat) / 802008628214245819189083706065763728629000720199701128847872475791003681)
def q11EdgeS002G031082E2LogP4 : Rat := ((114418730431713452125070235610413078970963031848569986838806433725354257118721363978608001 : Rat) / 745141446858609445706760207750794081779362207177367748872959828819158063023233551619195909037441)
def q11EdgeS002G031082E2LogP5 : Rat := ((2104366627123893735087837298010840465033949732628239915793903301121757395528021693387107804165916843258067521249 : Rat) / 692306486855173974733591529070202676343282645614648749894302966735379376314071585592026361531753916903745729803659480801)
def q11EdgeS002G031082E2LogP6 : Rat := ((38703094193093616838952784307096259669596534930038214416976703218015992759913833375100106057619660704226520327959860109950420591912001 : Rat) / 643217839730096375051047462397918439506800660937540524679640852373932031865876732261067578379585530193127870093420629899670459112847773355549761)
theorem q11EdgeS002G031082E2LogH6_exact : hsum (q11EdgeS002G031082E2LogY ^ 2) 6 0 = q11EdgeS002G031082E2LogH6 := by
  have hBridge1 : q11EdgeS002G031082E2LogY = N3.frac (-135616377807) (963895249969) := rfl
  have hInt2 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-135616377807 : Int) * (-135616377807 : Int) * (929094052912800994500961 : Int) = (18391801929490962129249 : Int) * 963895249969 * 963895249969 := rfl
  have hBridge6 : (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) = N3.frac (18391801929490962129249) (929094052912800994500961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E2LogY ^ 2) = (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) := pow_two q11EdgeS002G031082E2LogY
  have hBridge8 : (q11EdgeS002G031082E2LogY ^ 2) = N3.frac (18391801929490962129249) (929094052912800994500961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G031082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G031082E2LogH5_exact : hsum (q11EdgeS002G031082E2LogY ^ 2) 5 1 = q11EdgeS002G031082E2LogH5 := by
  have hBridge1 : q11EdgeS002G031082E2LogY = N3.frac (-135616377807) (963895249969) := rfl
  have hInt2 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-135616377807 : Int) * (-135616377807 : Int) * (929094052912800994500961 : Int) = (18391801929490962129249 : Int) * 963895249969 * 963895249969 := rfl
  have hBridge6 : (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) = N3.frac (18391801929490962129249) (929094052912800994500961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E2LogY ^ 2) = (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) := pow_two q11EdgeS002G031082E2LogY
  have hBridge8 : (q11EdgeS002G031082E2LogY ^ 2) = N3.frac (18391801929490962129249) (929094052912800994500961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18391801929490962129249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 929094052912800994500961 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G031082E2LogY ^ 2) * q11EdgeS002G031082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082E2LogY ^ 2) * q11EdgeS002G031082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082E2LogY ^ 2) * q11EdgeS002G031082E2LogH6)) = q11EdgeS002G031082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082E2LogY ^ 2) 5 0 q11EdgeS002G031082E2LogH6 q11EdgeS002G031082E2LogH5 q11EdgeS002G031082E2LogH6_exact hBridge32
theorem q11EdgeS002G031082E2LogH4_exact : hsum (q11EdgeS002G031082E2LogY ^ 2) 4 2 = q11EdgeS002G031082E2LogH4 := by
  have hBridge1 : q11EdgeS002G031082E2LogY = N3.frac (-135616377807) (963895249969) := rfl
  have hInt2 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-135616377807 : Int) * (-135616377807 : Int) * (929094052912800994500961 : Int) = (18391801929490962129249 : Int) * 963895249969 * 963895249969 := rfl
  have hBridge6 : (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) = N3.frac (18391801929490962129249) (929094052912800994500961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E2LogY ^ 2) = (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) := pow_two q11EdgeS002G031082E2LogY
  have hBridge8 : (q11EdgeS002G031082E2LogY ^ 2) = N3.frac (18391801929490962129249) (929094052912800994500961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082E2LogH4 = N3.frac (10385560799406229598673812) (91980311238367298455595139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10220034582040810939510571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18391801929490962129249 : Int) * (1 : Int) * (10220034582040810939510571 : Int) = (18391801929490962129249 : Int) * 929094052912800994500961 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G031082E2LogY ^ 2) * q11EdgeS002G031082E2LogH5) = N3.frac (18391801929490962129249) (10220034582040810939510571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10220034582040810939510571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91980311238367298455595139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10220034582040810939510571 + (18391801929490962129249 : Int) * 9) * (91980311238367298455595139 : Int) = (10385560799406229598673812 : Int) * 9 * 10220034582040810939510571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082E2LogY ^ 2) * q11EdgeS002G031082E2LogH5)) = N3.frac (10385560799406229598673812) (91980311238367298455595139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91980311238367298455595139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91980311238367298455595139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10385560799406229598673812 : Int) * 91980311238367298455595139 = (10385560799406229598673812 : Int) * 91980311238367298455595139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082E2LogY ^ 2) * q11EdgeS002G031082E2LogH5)) = q11EdgeS002G031082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082E2LogY ^ 2) 4 1 q11EdgeS002G031082E2LogH5 q11EdgeS002G031082E2LogH4 q11EdgeS002G031082E2LogH5_exact hBridge32
theorem q11EdgeS002G031082E2LogH3_exact : hsum (q11EdgeS002G031082E2LogY ^ 2) 3 3 = q11EdgeS002G031082E2LogH3 := by
  have hBridge1 : q11EdgeS002G031082E2LogY = N3.frac (-135616377807) (963895249969) := rfl
  have hInt2 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-135616377807 : Int) * (-135616377807 : Int) * (929094052912800994500961 : Int) = (18391801929490962129249 : Int) * 963895249969 * 963895249969 := rfl
  have hBridge6 : (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) = N3.frac (18391801929490962129249) (929094052912800994500961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E2LogY ^ 2) = (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) := pow_two q11EdgeS002G031082E2LogY
  have hBridge8 : (q11EdgeS002G031082E2LogY ^ 2) = N3.frac (18391801929490962129249) (929094052912800994500961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082E2LogH3 = N3.frac (9643936044075676345301001201528144267642723457655) (66467613455160968368338081779401332399630104111117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082E2LogH4 = N3.frac (10385560799406229598673812) (91980311238367298455595139) := rfl
  have hInt19 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91980311238367298455595139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9495373350737281195476868825628761771375729158731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18391801929490962129249 : Int) * (10385560799406229598673812 : Int) * (9495373350737281195476868825628761771375729158731 : Int) = (21223241905485021403447482271340356609570614132 : Int) * 929094052912800994500961 * 91980311238367298455595139 := rfl
  have hBridge23 : ((q11EdgeS002G031082E2LogY ^ 2) * q11EdgeS002G031082E2LogH4) = N3.frac (21223241905485021403447482271340356609570614132) (9495373350737281195476868825628761771375729158731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9495373350737281195476868825628761771375729158731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66467613455160968368338081779401332399630104111117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9495373350737281195476868825628761771375729158731 + (21223241905485021403447482271340356609570614132 : Int) * 7) * (66467613455160968368338081779401332399630104111117 : Int) = (9643936044075676345301001201528144267642723457655 : Int) * 7 * 9495373350737281195476868825628761771375729158731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082E2LogY ^ 2) * q11EdgeS002G031082E2LogH4)) = N3.frac (9643936044075676345301001201528144267642723457655) (66467613455160968368338081779401332399630104111117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66467613455160968368338081779401332399630104111117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66467613455160968368338081779401332399630104111117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9643936044075676345301001201528144267642723457655 : Int) * 66467613455160968368338081779401332399630104111117 = (9643936044075676345301001201528144267642723457655 : Int) * 66467613455160968368338081779401332399630104111117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082E2LogY ^ 2) * q11EdgeS002G031082E2LogH4)) = q11EdgeS002G031082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082E2LogY ^ 2) 3 2 q11EdgeS002G031082E2LogH4 q11EdgeS002G031082E2LogH3 q11EdgeS002G031082E2LogH4_exact hBridge32
theorem q11EdgeS002G031082E2LogH2_exact : hsum (q11EdgeS002G031082E2LogY ^ 2) 2 4 = q11EdgeS002G031082E2LogH2 := by
  have hBridge1 : q11EdgeS002G031082E2LogY = N3.frac (-135616377807) (963895249969) := rfl
  have hInt2 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-135616377807 : Int) * (-135616377807 : Int) * (929094052912800994500961 : Int) = (18391801929490962129249 : Int) * 963895249969 * 963895249969 := rfl
  have hBridge6 : (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) = N3.frac (18391801929490962129249) (929094052912800994500961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E2LogY ^ 2) = (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) := pow_two q11EdgeS002G031082E2LogY
  have hBridge8 : (q11EdgeS002G031082E2LogY ^ 2) = N3.frac (18391801929490962129249) (929094052912800994500961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082E2LogH2 = N3.frac (62641511180213520380579581346836184122408732948544758441582513527349538912) (308773321862484640387797226835319035522165277276884934606430903179536417185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082E2LogH3 = N3.frac (9643936044075676345301001201528144267642723457655) (66467613455160968368338081779401332399630104111117) := rfl
  have hInt19 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66467613455160968368338081779401332399630104111117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61754664372496928077559445367063807104433055455376986921286180635907283437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18391801929490962129249 : Int) * (9643936044075676345301001201528144267642723457655 : Int) * (61754664372496928077559445367063807104433055455376986921286180635907283437 : Int) = (177369361543318460604027195954475403595135498633554304059266578288451095 : Int) * 929094052912800994500961 * 66467613455160968368338081779401332399630104111117 := rfl
  have hBridge23 : ((q11EdgeS002G031082E2LogY ^ 2) * q11EdgeS002G031082E2LogH3) = N3.frac (177369361543318460604027195954475403595135498633554304059266578288451095) (61754664372496928077559445367063807104433055455376986921286180635907283437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61754664372496928077559445367063807104433055455376986921286180635907283437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (308773321862484640387797226835319035522165277276884934606430903179536417185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61754664372496928077559445367063807104433055455376986921286180635907283437 + (177369361543318460604027195954475403595135498633554304059266578288451095 : Int) * 5) * (308773321862484640387797226835319035522165277276884934606430903179536417185 : Int) = (62641511180213520380579581346836184122408732948544758441582513527349538912 : Int) * 5 * 61754664372496928077559445367063807104433055455376986921286180635907283437 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082E2LogY ^ 2) * q11EdgeS002G031082E2LogH3)) = N3.frac (62641511180213520380579581346836184122408732948544758441582513527349538912) (308773321862484640387797226835319035522165277276884934606430903179536417185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (308773321862484640387797226835319035522165277276884934606430903179536417185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (308773321862484640387797226835319035522165277276884934606430903179536417185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62641511180213520380579581346836184122408732948544758441582513527349538912 : Int) * 308773321862484640387797226835319035522165277276884934606430903179536417185 = (62641511180213520380579581346836184122408732948544758441582513527349538912 : Int) * 308773321862484640387797226835319035522165277276884934606430903179536417185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082E2LogY ^ 2) * q11EdgeS002G031082E2LogH3)) = q11EdgeS002G031082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082E2LogY ^ 2) 2 3 q11EdgeS002G031082E2LogH3 q11EdgeS002G031082E2LogH2 q11EdgeS002G031082E2LogH3_exact hBridge32
theorem q11EdgeS002G031082E2LogH1_exact : hsum (q11EdgeS002G031082E2LogY ^ 2) 1 5 = q11EdgeS002G031082E2LogH1 := by
  have hBridge1 : q11EdgeS002G031082E2LogY = N3.frac (-135616377807) (963895249969) := rfl
  have hInt2 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-135616377807 : Int) * (-135616377807 : Int) * (929094052912800994500961 : Int) = (18391801929490962129249 : Int) * 963895249969 * 963895249969 := rfl
  have hBridge6 : (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) = N3.frac (18391801929490962129249) (929094052912800994500961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E2LogY ^ 2) = (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) := pow_two q11EdgeS002G031082E2LogY
  have hBridge8 : (q11EdgeS002G031082E2LogY ^ 2) = N3.frac (18391801929490962129249) (929094052912800994500961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082E2LogH1 = N3.frac (290335727839136078698530191065887506156883205171974065348185012283372154949469402482793566675926049) (860638371121693909791308039952167164455163349289859749948268602286127562791834752120171274938244355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082E2LogH2 = N3.frac (62641511180213520380579581346836184122408732948544758441582513527349538912) (308773321862484640387797226835319035522165277276884934606430903179536417185) := rfl
  have hInt19 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (308773321862484640387797226835319035522165277276884934606430903179536417185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (286879457040564636597102679984055721485054449763286583316089534095375854263944917373390424979414785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18391801929490962129249 : Int) * (62641511180213520380579581346836184122408732948544758441582513527349538912 : Int) * (286879457040564636597102679984055721485054449763286583316089534095375854263944917373390424979414785 : Int) = (1152090266190480700475837027277261557276251802895827344031826062665433561841495036467713898837088 : Int) * 929094052912800994500961 * 308773321862484640387797226835319035522165277276884934606430903179536417185 := rfl
  have hBridge23 : ((q11EdgeS002G031082E2LogY ^ 2) * q11EdgeS002G031082E2LogH2) = N3.frac (1152090266190480700475837027277261557276251802895827344031826062665433561841495036467713898837088) (286879457040564636597102679984055721485054449763286583316089534095375854263944917373390424979414785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (286879457040564636597102679984055721485054449763286583316089534095375854263944917373390424979414785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (860638371121693909791308039952167164455163349289859749948268602286127562791834752120171274938244355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 286879457040564636597102679984055721485054449763286583316089534095375854263944917373390424979414785 + (1152090266190480700475837027277261557276251802895827344031826062665433561841495036467713898837088 : Int) * 3) * (860638371121693909791308039952167164455163349289859749948268602286127562791834752120171274938244355 : Int) = (290335727839136078698530191065887506156883205171974065348185012283372154949469402482793566675926049 : Int) * 3 * 286879457040564636597102679984055721485054449763286583316089534095375854263944917373390424979414785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082E2LogY ^ 2) * q11EdgeS002G031082E2LogH2)) = N3.frac (290335727839136078698530191065887506156883205171974065348185012283372154949469402482793566675926049) (860638371121693909791308039952167164455163349289859749948268602286127562791834752120171274938244355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (860638371121693909791308039952167164455163349289859749948268602286127562791834752120171274938244355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (860638371121693909791308039952167164455163349289859749948268602286127562791834752120171274938244355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (290335727839136078698530191065887506156883205171974065348185012283372154949469402482793566675926049 : Int) * 860638371121693909791308039952167164455163349289859749948268602286127562791834752120171274938244355 = (290335727839136078698530191065887506156883205171974065348185012283372154949469402482793566675926049 : Int) * 860638371121693909791308039952167164455163349289859749948268602286127562791834752120171274938244355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082E2LogY ^ 2) * q11EdgeS002G031082E2LogH2)) = q11EdgeS002G031082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082E2LogY ^ 2) 1 4 q11EdgeS002G031082E2LogH2 q11EdgeS002G031082E2LogH1 q11EdgeS002G031082E2LogH2_exact hBridge32
theorem q11EdgeS002G031082E2LogH0_exact : hsum (q11EdgeS002G031082E2LogY ^ 2) 0 6 = q11EdgeS002G031082E2LogH0 := by
  have hBridge1 : q11EdgeS002G031082E2LogY = N3.frac (-135616377807) (963895249969) := rfl
  have hInt2 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-135616377807 : Int) * (-135616377807 : Int) * (929094052912800994500961 : Int) = (18391801929490962129249 : Int) * 963895249969 * 963895249969 := rfl
  have hBridge6 : (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) = N3.frac (18391801929490962129249) (929094052912800994500961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E2LogY ^ 2) = (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) := pow_two q11EdgeS002G031082E2LogY
  have hBridge8 : (q11EdgeS002G031082E2LogY ^ 2) = N3.frac (18391801929490962129249) (929094052912800994500961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082E2LogH0 = N3.frac (268317929839065975532778766622848302131232346173767203831725762620423114639655151075150612243306862982088932716130868077452) (266537997439241980272432738692028030392163818561639768709306642193121059880917560452930149189725258007942105974408900108385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082E2LogH1 = N3.frac (290335727839136078698530191065887506156883205171974065348185012283372154949469402482793566675926049) (860638371121693909791308039952167164455163349289859749948268602286127562791834752120171274938244355) := rfl
  have hInt19 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (860638371121693909791308039952167164455163349289859749948268602286127562791834752120171274938244355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (266537997439241980272432738692028030392163818561639768709306642193121059880917560452930149189725258007942105974408900108385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18391801929490962129249 : Int) * (290335727839136078698530191065887506156883205171974065348185012283372154949469402482793566675926049 : Int) * (266537997439241980272432738692028030392163818561639768709306642193121059880917560452930149189725258007942105974408900108385 : Int) = (1779932399823995260346027930820271739068527612127435122419120427302054758737590622220463053581604974146826741721967969067 : Int) * 929094052912800994500961 * 860638371121693909791308039952167164455163349289859749948268602286127562791834752120171274938244355 := rfl
  have hBridge23 : ((q11EdgeS002G031082E2LogY ^ 2) * q11EdgeS002G031082E2LogH1) = N3.frac (1779932399823995260346027930820271739068527612127435122419120427302054758737590622220463053581604974146826741721967969067) (266537997439241980272432738692028030392163818561639768709306642193121059880917560452930149189725258007942105974408900108385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (266537997439241980272432738692028030392163818561639768709306642193121059880917560452930149189725258007942105974408900108385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (266537997439241980272432738692028030392163818561639768709306642193121059880917560452930149189725258007942105974408900108385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 266537997439241980272432738692028030392163818561639768709306642193121059880917560452930149189725258007942105974408900108385 + (1779932399823995260346027930820271739068527612127435122419120427302054758737590622220463053581604974146826741721967969067 : Int) * 1) * (266537997439241980272432738692028030392163818561639768709306642193121059880917560452930149189725258007942105974408900108385 : Int) = (268317929839065975532778766622848302131232346173767203831725762620423114639655151075150612243306862982088932716130868077452 : Int) * 1 * 266537997439241980272432738692028030392163818561639768709306642193121059880917560452930149189725258007942105974408900108385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082E2LogY ^ 2) * q11EdgeS002G031082E2LogH1)) = N3.frac (268317929839065975532778766622848302131232346173767203831725762620423114639655151075150612243306862982088932716130868077452) (266537997439241980272432738692028030392163818561639768709306642193121059880917560452930149189725258007942105974408900108385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (266537997439241980272432738692028030392163818561639768709306642193121059880917560452930149189725258007942105974408900108385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (266537997439241980272432738692028030392163818561639768709306642193121059880917560452930149189725258007942105974408900108385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (268317929839065975532778766622848302131232346173767203831725762620423114639655151075150612243306862982088932716130868077452 : Int) * 266537997439241980272432738692028030392163818561639768709306642193121059880917560452930149189725258007942105974408900108385 = (268317929839065975532778766622848302131232346173767203831725762620423114639655151075150612243306862982088932716130868077452 : Int) * 266537997439241980272432738692028030392163818561639768709306642193121059880917560452930149189725258007942105974408900108385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082E2LogY ^ 2) * q11EdgeS002G031082E2LogH1)) = q11EdgeS002G031082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082E2LogY ^ 2) 0 5 q11EdgeS002G031082E2LogH1 q11EdgeS002G031082E2LogH0 q11EdgeS002G031082E2LogH1_exact hBridge32
theorem q11EdgeS002G031082E2LogP0_exact : (q11EdgeS002G031082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G031082E2LogP0 := by
  have hBridge1 : q11EdgeS002G031082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G031082E2LogP1_exact : (q11EdgeS002G031082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G031082E2LogP1 := by
  have hBridge1 : q11EdgeS002G031082E2LogP1 = N3.frac (18391801929490962129249) (929094052912800994500961) := rfl
  have hBridge2 : q11EdgeS002G031082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082E2LogY = N3.frac (-135616377807) (963895249969) := rfl
  have hInt4 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-135616377807 : Int) * (-135616377807 : Int) * (929094052912800994500961 : Int) = (18391801929490962129249 : Int) * 963895249969 * 963895249969 := rfl
  have hBridge8 : (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) = N3.frac (18391801929490962129249) (929094052912800994500961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E2LogY ^ 2) = (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) := pow_two q11EdgeS002G031082E2LogY
  have hBridge10 : (q11EdgeS002G031082E2LogY ^ 2) = N3.frac (18391801929490962129249) (929094052912800994500961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18391801929490962129249 : Int) * (929094052912800994500961 : Int) = (18391801929490962129249 : Int) * 1 * 929094052912800994500961 := rfl
  have hBridge15 : (q11EdgeS002G031082E2LogP0 * (q11EdgeS002G031082E2LogY ^ 2)) = N3.frac (18391801929490962129249) (929094052912800994500961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18391801929490962129249 : Int) * 929094052912800994500961 = (18391801929490962129249 : Int) * 929094052912800994500961 := rfl
  have hBridge19 : (q11EdgeS002G031082E2LogP0 * (q11EdgeS002G031082E2LogY ^ 2)) = q11EdgeS002G031082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E2LogY ^ 2) 0 q11EdgeS002G031082E2LogP0 q11EdgeS002G031082E2LogP1 q11EdgeS002G031082E2LogP0_exact hBridge19
theorem q11EdgeS002G031082E2LogP2_exact : (q11EdgeS002G031082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G031082E2LogP2 := by
  have hBridge1 : q11EdgeS002G031082E2LogP2 = N3.frac (338258378213627477512816454854998711781304001) (863215759157934654134260802329887433761429923521) := rfl
  have hBridge2 : q11EdgeS002G031082E2LogP1 = N3.frac (18391801929490962129249) (929094052912800994500961) := rfl
  have hBridge3 : q11EdgeS002G031082E2LogY = N3.frac (-135616377807) (963895249969) := rfl
  have hInt4 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-135616377807 : Int) * (-135616377807 : Int) * (929094052912800994500961 : Int) = (18391801929490962129249 : Int) * 963895249969 * 963895249969 := rfl
  have hBridge8 : (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) = N3.frac (18391801929490962129249) (929094052912800994500961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E2LogY ^ 2) = (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) := pow_two q11EdgeS002G031082E2LogY
  have hBridge10 : (q11EdgeS002G031082E2LogY ^ 2) = N3.frac (18391801929490962129249) (929094052912800994500961) := hBridge9.trans hBridge8
  have hInt11 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (863215759157934654134260802329887433761429923521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18391801929490962129249 : Int) * (18391801929490962129249 : Int) * (863215759157934654134260802329887433761429923521 : Int) = (338258378213627477512816454854998711781304001 : Int) * 929094052912800994500961 * 929094052912800994500961 := rfl
  have hBridge15 : (q11EdgeS002G031082E2LogP1 * (q11EdgeS002G031082E2LogY ^ 2)) = N3.frac (338258378213627477512816454854998711781304001) (863215759157934654134260802329887433761429923521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (863215759157934654134260802329887433761429923521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (863215759157934654134260802329887433761429923521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (338258378213627477512816454854998711781304001 : Int) * 863215759157934654134260802329887433761429923521 = (338258378213627477512816454854998711781304001 : Int) * 863215759157934654134260802329887433761429923521 := rfl
  have hBridge19 : (q11EdgeS002G031082E2LogP1 * (q11EdgeS002G031082E2LogY ^ 2)) = q11EdgeS002G031082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E2LogY ^ 2) 1 q11EdgeS002G031082E2LogP1 q11EdgeS002G031082E2LogP2 q11EdgeS002G031082E2LogP1_exact hBridge19
theorem q11EdgeS002G031082E2LogP3_exact : (q11EdgeS002G031082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G031082E2LogP3 := by
  have hBridge1 : q11EdgeS002G031082E2LogP3 = N3.frac (6221181093095877468611697895972891955994435802814519002960722825249) (802008628214245819189083706065763728629000720199701128847872475791003681) := rfl
  have hBridge2 : q11EdgeS002G031082E2LogP2 = N3.frac (338258378213627477512816454854998711781304001) (863215759157934654134260802329887433761429923521) := rfl
  have hBridge3 : q11EdgeS002G031082E2LogY = N3.frac (-135616377807) (963895249969) := rfl
  have hInt4 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-135616377807 : Int) * (-135616377807 : Int) * (929094052912800994500961 : Int) = (18391801929490962129249 : Int) * 963895249969 * 963895249969 := rfl
  have hBridge8 : (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) = N3.frac (18391801929490962129249) (929094052912800994500961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E2LogY ^ 2) = (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) := pow_two q11EdgeS002G031082E2LogY
  have hBridge10 : (q11EdgeS002G031082E2LogY ^ 2) = N3.frac (18391801929490962129249) (929094052912800994500961) := hBridge9.trans hBridge8
  have hInt11 : (863215759157934654134260802329887433761429923521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (802008628214245819189083706065763728629000720199701128847872475791003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (338258378213627477512816454854998711781304001 : Int) * (18391801929490962129249 : Int) * (802008628214245819189083706065763728629000720199701128847872475791003681 : Int) = (6221181093095877468611697895972891955994435802814519002960722825249 : Int) * 863215759157934654134260802329887433761429923521 * 929094052912800994500961 := rfl
  have hBridge15 : (q11EdgeS002G031082E2LogP2 * (q11EdgeS002G031082E2LogY ^ 2)) = N3.frac (6221181093095877468611697895972891955994435802814519002960722825249) (802008628214245819189083706065763728629000720199701128847872475791003681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (802008628214245819189083706065763728629000720199701128847872475791003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (802008628214245819189083706065763728629000720199701128847872475791003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6221181093095877468611697895972891955994435802814519002960722825249 : Int) * 802008628214245819189083706065763728629000720199701128847872475791003681 = (6221181093095877468611697895972891955994435802814519002960722825249 : Int) * 802008628214245819189083706065763728629000720199701128847872475791003681 := rfl
  have hBridge19 : (q11EdgeS002G031082E2LogP2 * (q11EdgeS002G031082E2LogY ^ 2)) = q11EdgeS002G031082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E2LogY ^ 2) 2 q11EdgeS002G031082E2LogP2 q11EdgeS002G031082E2LogP3 q11EdgeS002G031082E2LogP2_exact hBridge19
theorem q11EdgeS002G031082E2LogP4_exact : (q11EdgeS002G031082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G031082E2LogP4 := by
  have hBridge1 : q11EdgeS002G031082E2LogP4 = N3.frac (114418730431713452125070235610413078970963031848569986838806433725354257118721363978608001) (745141446858609445706760207750794081779362207177367748872959828819158063023233551619195909037441) := rfl
  have hBridge2 : q11EdgeS002G031082E2LogP3 = N3.frac (6221181093095877468611697895972891955994435802814519002960722825249) (802008628214245819189083706065763728629000720199701128847872475791003681) := rfl
  have hBridge3 : q11EdgeS002G031082E2LogY = N3.frac (-135616377807) (963895249969) := rfl
  have hInt4 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-135616377807 : Int) * (-135616377807 : Int) * (929094052912800994500961 : Int) = (18391801929490962129249 : Int) * 963895249969 * 963895249969 := rfl
  have hBridge8 : (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) = N3.frac (18391801929490962129249) (929094052912800994500961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E2LogY ^ 2) = (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) := pow_two q11EdgeS002G031082E2LogY
  have hBridge10 : (q11EdgeS002G031082E2LogY ^ 2) = N3.frac (18391801929490962129249) (929094052912800994500961) := hBridge9.trans hBridge8
  have hInt11 : (802008628214245819189083706065763728629000720199701128847872475791003681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (745141446858609445706760207750794081779362207177367748872959828819158063023233551619195909037441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6221181093095877468611697895972891955994435802814519002960722825249 : Int) * (18391801929490962129249 : Int) * (745141446858609445706760207750794081779362207177367748872959828819158063023233551619195909037441 : Int) = (114418730431713452125070235610413078970963031848569986838806433725354257118721363978608001 : Int) * 802008628214245819189083706065763728629000720199701128847872475791003681 * 929094052912800994500961 := rfl
  have hBridge15 : (q11EdgeS002G031082E2LogP3 * (q11EdgeS002G031082E2LogY ^ 2)) = N3.frac (114418730431713452125070235610413078970963031848569986838806433725354257118721363978608001) (745141446858609445706760207750794081779362207177367748872959828819158063023233551619195909037441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (745141446858609445706760207750794081779362207177367748872959828819158063023233551619195909037441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (745141446858609445706760207750794081779362207177367748872959828819158063023233551619195909037441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114418730431713452125070235610413078970963031848569986838806433725354257118721363978608001 : Int) * 745141446858609445706760207750794081779362207177367748872959828819158063023233551619195909037441 = (114418730431713452125070235610413078970963031848569986838806433725354257118721363978608001 : Int) * 745141446858609445706760207750794081779362207177367748872959828819158063023233551619195909037441 := rfl
  have hBridge19 : (q11EdgeS002G031082E2LogP3 * (q11EdgeS002G031082E2LogY ^ 2)) = q11EdgeS002G031082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E2LogY ^ 2) 3 q11EdgeS002G031082E2LogP3 q11EdgeS002G031082E2LogP4 q11EdgeS002G031082E2LogP3_exact hBridge19
theorem q11EdgeS002G031082E2LogP5_exact : (q11EdgeS002G031082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G031082E2LogP5 := by
  have hBridge1 : q11EdgeS002G031082E2LogP5 = N3.frac (2104366627123893735087837298010840465033949732628239915793903301121757395528021693387107804165916843258067521249) (692306486855173974733591529070202676343282645614648749894302966735379376314071585592026361531753916903745729803659480801) := rfl
  have hBridge2 : q11EdgeS002G031082E2LogP4 = N3.frac (114418730431713452125070235610413078970963031848569986838806433725354257118721363978608001) (745141446858609445706760207750794081779362207177367748872959828819158063023233551619195909037441) := rfl
  have hBridge3 : q11EdgeS002G031082E2LogY = N3.frac (-135616377807) (963895249969) := rfl
  have hInt4 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-135616377807 : Int) * (-135616377807 : Int) * (929094052912800994500961 : Int) = (18391801929490962129249 : Int) * 963895249969 * 963895249969 := rfl
  have hBridge8 : (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) = N3.frac (18391801929490962129249) (929094052912800994500961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E2LogY ^ 2) = (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) := pow_two q11EdgeS002G031082E2LogY
  have hBridge10 : (q11EdgeS002G031082E2LogY ^ 2) = N3.frac (18391801929490962129249) (929094052912800994500961) := hBridge9.trans hBridge8
  have hInt11 : (745141446858609445706760207750794081779362207177367748872959828819158063023233551619195909037441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (692306486855173974733591529070202676343282645614648749894302966735379376314071585592026361531753916903745729803659480801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114418730431713452125070235610413078970963031848569986838806433725354257118721363978608001 : Int) * (18391801929490962129249 : Int) * (692306486855173974733591529070202676343282645614648749894302966735379376314071585592026361531753916903745729803659480801 : Int) = (2104366627123893735087837298010840465033949732628239915793903301121757395528021693387107804165916843258067521249 : Int) * 745141446858609445706760207750794081779362207177367748872959828819158063023233551619195909037441 * 929094052912800994500961 := rfl
  have hBridge15 : (q11EdgeS002G031082E2LogP4 * (q11EdgeS002G031082E2LogY ^ 2)) = N3.frac (2104366627123893735087837298010840465033949732628239915793903301121757395528021693387107804165916843258067521249) (692306486855173974733591529070202676343282645614648749894302966735379376314071585592026361531753916903745729803659480801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (692306486855173974733591529070202676343282645614648749894302966735379376314071585592026361531753916903745729803659480801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (692306486855173974733591529070202676343282645614648749894302966735379376314071585592026361531753916903745729803659480801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2104366627123893735087837298010840465033949732628239915793903301121757395528021693387107804165916843258067521249 : Int) * 692306486855173974733591529070202676343282645614648749894302966735379376314071585592026361531753916903745729803659480801 = (2104366627123893735087837298010840465033949732628239915793903301121757395528021693387107804165916843258067521249 : Int) * 692306486855173974733591529070202676343282645614648749894302966735379376314071585592026361531753916903745729803659480801 := rfl
  have hBridge19 : (q11EdgeS002G031082E2LogP4 * (q11EdgeS002G031082E2LogY ^ 2)) = q11EdgeS002G031082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E2LogY ^ 2) 4 q11EdgeS002G031082E2LogP4 q11EdgeS002G031082E2LogP5 q11EdgeS002G031082E2LogP4_exact hBridge19
theorem q11EdgeS002G031082E2LogP6_exact : (q11EdgeS002G031082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G031082E2LogP6 := by
  have hBridge1 : q11EdgeS002G031082E2LogP6 = N3.frac (38703094193093616838952784307096259669596534930038214416976703218015992759913833375100106057619660704226520327959860109950420591912001) (643217839730096375051047462397918439506800660937540524679640852373932031865876732261067578379585530193127870093420629899670459112847773355549761) := rfl
  have hBridge2 : q11EdgeS002G031082E2LogP5 = N3.frac (2104366627123893735087837298010840465033949732628239915793903301121757395528021693387107804165916843258067521249) (692306486855173974733591529070202676343282645614648749894302966735379376314071585592026361531753916903745729803659480801) := rfl
  have hBridge3 : q11EdgeS002G031082E2LogY = N3.frac (-135616377807) (963895249969) := rfl
  have hInt4 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-135616377807 : Int) * (-135616377807 : Int) * (929094052912800994500961 : Int) = (18391801929490962129249 : Int) * 963895249969 * 963895249969 := rfl
  have hBridge8 : (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) = N3.frac (18391801929490962129249) (929094052912800994500961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E2LogY ^ 2) = (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) := pow_two q11EdgeS002G031082E2LogY
  have hBridge10 : (q11EdgeS002G031082E2LogY ^ 2) = N3.frac (18391801929490962129249) (929094052912800994500961) := hBridge9.trans hBridge8
  have hInt11 : (692306486855173974733591529070202676343282645614648749894302966735379376314071585592026361531753916903745729803659480801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (643217839730096375051047462397918439506800660937540524679640852373932031865876732261067578379585530193127870093420629899670459112847773355549761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2104366627123893735087837298010840465033949732628239915793903301121757395528021693387107804165916843258067521249 : Int) * (18391801929490962129249 : Int) * (643217839730096375051047462397918439506800660937540524679640852373932031865876732261067578379585530193127870093420629899670459112847773355549761 : Int) = (38703094193093616838952784307096259669596534930038214416976703218015992759913833375100106057619660704226520327959860109950420591912001 : Int) * 692306486855173974733591529070202676343282645614648749894302966735379376314071585592026361531753916903745729803659480801 * 929094052912800994500961 := rfl
  have hBridge15 : (q11EdgeS002G031082E2LogP5 * (q11EdgeS002G031082E2LogY ^ 2)) = N3.frac (38703094193093616838952784307096259669596534930038214416976703218015992759913833375100106057619660704226520327959860109950420591912001) (643217839730096375051047462397918439506800660937540524679640852373932031865876732261067578379585530193127870093420629899670459112847773355549761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (643217839730096375051047462397918439506800660937540524679640852373932031865876732261067578379585530193127870093420629899670459112847773355549761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (643217839730096375051047462397918439506800660937540524679640852373932031865876732261067578379585530193127870093420629899670459112847773355549761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38703094193093616838952784307096259669596534930038214416976703218015992759913833375100106057619660704226520327959860109950420591912001 : Int) * 643217839730096375051047462397918439506800660937540524679640852373932031865876732261067578379585530193127870093420629899670459112847773355549761 = (38703094193093616838952784307096259669596534930038214416976703218015992759913833375100106057619660704226520327959860109950420591912001 : Int) * 643217839730096375051047462397918439506800660937540524679640852373932031865876732261067578379585530193127870093420629899670459112847773355549761 := rfl
  have hBridge19 : (q11EdgeS002G031082E2LogP5 * (q11EdgeS002G031082E2LogY ^ 2)) = q11EdgeS002G031082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E2LogY ^ 2) 5 q11EdgeS002G031082E2LogP5 q11EdgeS002G031082E2LogP6 q11EdgeS002G031082E2LogP5_exact hBridge19
def q11EdgeS002G031082E2LogPositive : QI := ⟨((-114731691367 : Rat) / 68719476736), ((-1835707061831 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G031082E2LogPositive_exact : logPos q11EdgeS002G031082E2LogArgument q11EdgeS002G031082E2LogK = q11EdgeS002G031082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G031082E2LogArgument q11EdgeS002G031082E2LogK q11EdgeS002G031082E2LogDown q11EdgeS002G031082E2LogUp q11EdgeS002G031082E2LogY q11EdgeS002G031082E2LogH0 q11EdgeS002G031082E2LogP6 q11EdgeS002G031082E2LogPositive
    q11EdgeS002G031082E2LogDown_exact q11EdgeS002G031082E2LogUp_exact q11EdgeS002G031082E2LogY_exact q11EdgeS002G031082E2LogH0_exact q11EdgeS002G031082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082E2LogDown = N3.frac (414139436081) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G031082E2LogUp = N3.frac (828278872163) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G031082E2LogY = N3.frac (-135616377807) (963895249969) := rfl
  have hBridge7 : q11EdgeS002G031082E2LogH0 = N3.frac (268317929839065975532778766622848302131232346173767203831725762620423114639655151075150612243306862982088932716130868077452) (266537997439241980272432738692028030392163818561639768709306642193121059880917560452930149189725258007942105974408900108385) := rfl
  have hBridge8 : q11EdgeS002G031082E2LogP6 = N3.frac (38703094193093616838952784307096259669596534930038214416976703218015992759913833375100106057619660704226520327959860109950420591912001) (643217839730096375051047462397918439506800660937540524679640852373932031865876732261067578379585530193127870093420629899670459112847773355549761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (414139436081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 414139436080 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G031082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (963895249969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 963895249968 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-135616377807 : Int) * 1 < (0 : Int) * 963895249969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135616377806 rfl
  have hBridge16 : q11EdgeS002G031082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G031082E2LogY) = N3.frac (135616377807) (963895249969) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-135616377807) (963895249969))
  have hInt18 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (266537997439241980272432738692028030392163818561639768709306642193121059880917560452930149189725258007942105974408900108385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (256914709667934830464575121381291616462409472991269326894588470373410466386195249305858775011726690373998375225483155086990110767890065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-135616377807 : Int) * (268317929839065975532778766622848302131232346173767203831725762620423114639655151075150612243306862982088932716130868077452 : Int) * (256914709667934830464575121381291616462409472991269326894588470373410466386195249305858775011726690373998375225483155086990110767890065 : Int) = (-36388305745446890045852343326871676820277689153200623987309299076346499449167145632401287679415663337214955373304206488446606169907764 : Int) * 963895249969 * 266537997439241980272432738692028030392163818561639768709306642193121059880917560452930149189725258007942105974408900108385 := rfl
  have hBridge22 : (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogH0) = N3.frac (-36388305745446890045852343326871676820277689153200623987309299076346499449167145632401287679415663337214955373304206488446606169907764) (256914709667934830464575121381291616462409472991269326894588470373410466386195249305858775011726690373998375225483155086990110767890065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (256914709667934830464575121381291616462409472991269326894588470373410466386195249305858775011726690373998375225483155086990110767890065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (256914709667934830464575121381291616462409472991269326894588470373410466386195249305858775011726690373998375225483155086990110767890065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-36388305745446890045852343326871676820277689153200623987309299076346499449167145632401287679415663337214955373304206488446606169907764 : Int) * (256914709667934830464575121381291616462409472991269326894588470373410466386195249305858775011726690373998375225483155086990110767890065 : Int) = (-72776611490893780091704686653743353640555378306401247974618598152692998898334291264802575358831326674429910746608412976893212339815528 : Int) * 1 * 256914709667934830464575121381291616462409472991269326894588470373410466386195249305858775011726690373998375225483155086990110767890065 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogH0)) = N3.frac (-72776611490893780091704686653743353640555378306401247974618598152692998898334291264802575358831326674429910746608412976893212339815528) (256914709667934830464575121381291616462409472991269326894588470373410466386195249305858775011726690373998375225483155086990110767890065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (643217839730096375051047462397918439506800660937540524679640852373932031865876732261067578379585530193127870093420629899670459112847773355549761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (619994620411161424922290168903324722393682028149845037932149833044115442914775326324122620028992094592120385189678237439404292577303398477992694792513207409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (135616377807 : Int) * (38703094193093616838952784307096259669596534930038214416976703218015992759913833375100106057619660704226520327959860109950420591912001 : Int) * (619994620411161424922290168903324722393682028149845037932149833044115442914775326324122620028992094592120385189678237439404292577303398477992694792513207409 : Int) = (5248773444390491751351517870825747062468580672330134799320386818331769563096651071763221929555917217175535462505569934201904799031290496113361807 : Int) * 963895249969 * 643217839730096375051047462397918439506800660937540524679640852373932031865876732261067578379585530193127870093420629899670459112847773355549761 := rfl
  have hBridge32 : ((-q11EdgeS002G031082E2LogY) * q11EdgeS002G031082E2LogP6) = N3.frac (5248773444390491751351517870825747062468580672330134799320386818331769563096651071763221929555917217175535462505569934201904799031290496113361807) (619994620411161424922290168903324722393682028149845037932149833044115442914775326324122620028992094592120385189678237439404292577303398477992694792513207409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (963895249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-135616377807 : Int) * (-135616377807 : Int) * (929094052912800994500961 : Int) = (18391801929490962129249 : Int) * 963895249969 * 963895249969 := rfl
  have hBridge37 : (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) = N3.frac (18391801929490962129249) (929094052912800994500961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G031082E2LogY ^ 2) = (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogY) := pow_two q11EdgeS002G031082E2LogY
  have hBridge39 : (q11EdgeS002G031082E2LogY ^ 2) = N3.frac (18391801929490962129249) (929094052912800994500961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 929094052912800994500961 - (18391801929490962129249 : Int) * 1) * (929094052912800994500961 : Int) = (910702250983310032371712 : Int) * 1 * 929094052912800994500961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G031082E2LogY ^ 2)) = N3.frac (910702250983310032371712) (929094052912800994500961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (619994620411161424922290168903324722393682028149845037932149833044115442914775326324122620028992094592120385189678237439404292577303398477992694792513207409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (929094052912800994500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (607721569883926790747540510166464187511540879424232367224702754199974559428072596449200651480417277046480028774704292254645122337482371674542967380223459328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (910702250983310032371712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5248773444390491751351517870825747062468580672330134799320386818331769563096651071763221929555917217175535462505569934201904799031290496113361807 : Int) * 929094052912800994500961 * (607721569883926790747540510166464187511540879424232367224702754199974559428072596449200651480417277046480028774704292254645122337482371674542967380223459328 : Int) = (5248773444390491751351517870825747062468580672330134799320386818331769563096651071763221929555917217175535462505569934201904799031290496113361807 : Int) * 619994620411161424922290168903324722393682028149845037932149833044115442914775326324122620028992094592120385189678237439404292577303398477992694792513207409 * (910702250983310032371712 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G031082E2LogY) * q11EdgeS002G031082E2LogP6) / ((1 : Rat) - (q11EdgeS002G031082E2LogY ^ 2))) = N3.frac (5248773444390491751351517870825747062468580672330134799320386818331769563096651071763221929555917217175535462505569934201904799031290496113361807) (607721569883926790747540510166464187511540879424232367224702754199974559428072596449200651480417277046480028774704292254645122337482371674542967380223459328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (607721569883926790747540510166464187511540879424232367224702754199974559428072596449200651480417277046480028774704292254645122337482371674542967380223459328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (303860784941963395373770255083232093755770439712116183612351377099987279714036298224600325740208638523240014387352146127322561168741185837271483690111729664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5248773444390491751351517870825747062468580672330134799320386818331769563096651071763221929555917217175535462505569934201904799031290496113361807 : Int) * (303860784941963395373770255083232093755770439712116183612351377099987279714036298224600325740208638523240014387352146127322561168741185837271483690111729664 : Int) = (5248773444390491751351517870825747062468580672330134799320386818331769563096651071763221929555917217175535462505569934201904799031290496113361807 : Int) * 1 * 607721569883926790747540510166464187511540879424232367224702754199974559428072596449200651480417277046480028774704292254645122337482371674542967380223459328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G031082E2LogY) * q11EdgeS002G031082E2LogP6) / ((1 : Rat) - (q11EdgeS002G031082E2LogY ^ 2)))) = N3.frac (5248773444390491751351517870825747062468580672330134799320386818331769563096651071763221929555917217175535462505569934201904799031290496113361807) (303860784941963395373770255083232093755770439712116183612351377099987279714036298224600325740208638523240014387352146127322561168741185837271483690111729664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G031082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G031082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G031082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G031082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((828278872163 : Int) * 549755813888 - (414139436081 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G031082E2LogUp - q11EdgeS002G031082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (828278872162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (414139436081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (828278872162 : Int) = (1 : Int) * 1099511627776 * (414139436081 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G031082E2LogUp - q11EdgeS002G031082E2LogDown) / q11EdgeS002G031082E2LogDown) = N3.frac (1) (828278872162) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (256914709667934830464575121381291616462409472991269326894588470373410466386195249305858775011726690373998375225483155086990110767890065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (303860784941963395373770255083232093755770439712116183612351377099987279714036298224600325740208638523240014387352146127322561168741185837271483690111729664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (16712343171807986745557364029577765156567374184166390098679325740499300384271996402353017915711475118778200791304368037002740864280765221049931602956145131520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-72776611490893780091704686653743353640555378306401247974618598152692998898334291264802575358831326674429910746608412976893212339815528 : Int) * 303860784941963395373770255083232093755770439712116183612351377099987279714036298224600325740208638523240014387352146127322561168741185837271483690111729664 - (5248773444390491751351517870825747062468580672330134799320386818331769563096651071763221929555917217175535462505569934201904799031290496113361807 : Int) * 256914709667934830464575121381291616462409472991269326894588470373410466386195249305858775011726690373998375225483155086990110767890065) * (16712343171807986745557364029577765156567374184166390098679325740499300384271996402353017915711475118778200791304368037002740864280765221049931602956145131520 : Int) = (-4734130279124024842408258110051994214073241570347120575690352982626516080752653204287596371937707455931680832005618792280392055439615637193273224217263866809 : Int) * 256914709667934830464575121381291616462409472991269326894588470373410466386195249305858775011726690373998375225483155086990110767890065 * 303860784941963395373770255083232093755770439712116183612351377099987279714036298224600325740208638523240014387352146127322561168741185837271483690111729664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082E2LogY) * q11EdgeS002G031082E2LogP6) / ((1 : Rat) - (q11EdgeS002G031082E2LogY ^ 2))))) = N3.frac (-4734130279124024842408258110051994214073241570347120575690352982626516080752653204287596371937707455931680832005618792280392055439615637193273224217263866809) (16712343171807986745557364029577765156567374184166390098679325740499300384271996402353017915711475118778200791304368037002740864280765221049931602956145131520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G031082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (16712343171807986745557364029577765156567374184166390098679325740499300384271996402353017915711475118778200791304368037002740864280765221049931602956145131520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1593813244992064165645347979505325809151399057785643586986477445650033987452697410807897368975780021550960616236149600696825109890057108025544319434752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4734130279124024842408258110051994214073241570347120575690352982626516080752653204287596371937707455931680832005618792280392055439615637193273224217263866809 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 16712343171807986745557364029577765156567374184166390098679325740499300384271996402353017915711475118778200791304368037002740864280765221049931602956145131520) * (1593813244992064165645347979505325809151399057785643586986477445650033987452697410807897368975780021550960616236149600696825109890057108025544319434752000000000000000000000 : Int) = (-2660976159982866688499911524407581835636890353282995565002728933876580524183439252641419838890434997609381622117360795377929365989920037531516870044170515677134041357704297 : Int) * 16712343171807986745557364029577765156567374184166390098679325740499300384271996402353017915711475118778200791304368037002740864280765221049931602956145131520 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082E2LogY) * q11EdgeS002G031082E2LogP6) / ((1 : Rat) - (q11EdgeS002G031082E2LogY ^ 2))))) + ((q11EdgeS002G031082E2LogK : Rat) * L2.hi)) = N3.frac (-2660976159982866688499911524407581835636890353282995565002728933876580524183439252641419838890434997609381622117360795377929365989920037531516870044170515677134041357704297) (1593813244992064165645347979505325809151399057785643586986477445650033987452697410807897368975780021550960616236149600696825109890057108025544319434752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (256914709667934830464575121381291616462409472991269326894588470373410466386195249305858775011726690373998375225483155086990110767890065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (303860784941963395373770255083232093755770439712116183612351377099987279714036298224600325740208638523240014387352146127322561168741185837271483690111729664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (16712343171807986745557364029577765156567374184166390098679325740499300384271996402353017915711475118778200791304368037002740864280765221049931602956145131520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-72776611490893780091704686653743353640555378306401247974618598152692998898334291264802575358831326674429910746608412976893212339815528 : Int) * 303860784941963395373770255083232093755770439712116183612351377099987279714036298224600325740208638523240014387352146127322561168741185837271483690111729664 + (5248773444390491751351517870825747062468580672330134799320386818331769563096651071763221929555917217175535462505569934201904799031290496113361807 : Int) * 256914709667934830464575121381291616462409472991269326894588470373410466386195249305858775011726690373998375225483155086990110767890065) * (16712343171807986745557364029577765156567374184166390098679325740499300384271996402353017915711475118778200791304368037002740864280765221049931602956145131520 : Int) = (-4734130278546659763525304017403327248282409393475576701734038154701273530736158552346964754043753043680529938116309891404779362677406109299831269644794068039 : Int) * 256914709667934830464575121381291616462409472991269326894588470373410466386195249305858775011726690373998375225483155086990110767890065 * 303860784941963395373770255083232093755770439712116183612351377099987279714036298224600325740208638523240014387352146127322561168741185837271483690111729664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082E2LogY) * q11EdgeS002G031082E2LogP6) / ((1 : Rat) - (q11EdgeS002G031082E2LogY ^ 2))))) = N3.frac (-4734130278546659763525304017403327248282409393475576701734038154701273530736158552346964754043753043680529938116309891404779362677406109299831269644794068039) (16712343171807986745557364029577765156567374184166390098679325740499300384271996402353017915711475118778200791304368037002740864280765221049931602956145131520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (16712343171807986745557364029577765156567374184166390098679325740499300384271996402353017915711475118778200791304368037002740864280765221049931602956145131520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (828278872162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (16712343171807986745557364029577765156567374184166390098679325740499300384271996402353017915711475118778200791304368037002740864280765221049931602956145131520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4734130278546659763525304017403327248282409393475576701734038154701273530736158552346964754043753043680529938116309891404779362677406109299831269644794068039 : Int) * 828278872162 + (1 : Int) * 16712343171807986745557364029577765156567374184166390098679325740499300384271996402353017915711475118778200791304368037002740864280765221049931602956145131520) * (16712343171807986745557364029577765156567374184166390098679325740499300384271996402353017915711475118778200791304368037002740864280765221049931602956145131520 : Int) = (-4734130278526482569909119055269299277852825341563439121850918665740538614720022088600901834699492835408621583343342741135511490185565769901915744596139179079 : Int) * 16712343171807986745557364029577765156567374184166390098679325740499300384271996402353017915711475118778200791304368037002740864280765221049931602956145131520 * 828278872162 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082E2LogY) * q11EdgeS002G031082E2LogP6) / ((1 : Rat) - (q11EdgeS002G031082E2LogY ^ 2))))) + ((q11EdgeS002G031082E2LogUp - q11EdgeS002G031082E2LogDown) / q11EdgeS002G031082E2LogDown)) = N3.frac (-4734130278526482569909119055269299277852825341563439121850918665740538614720022088600901834699492835408621583343342741135511490185565769901915744596139179079) (16712343171807986745557364029577765156567374184166390098679325740499300384271996402353017915711475118778200791304368037002740864280765221049931602956145131520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G031082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (16712343171807986745557364029577765156567374184166390098679325740499300384271996402353017915711475118778200791304368037002740864280765221049931602956145131520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1593813244992064165645347979505325809151399057785643586986477445650033987452697410807897368975780021550960616236149600696825109890057108025544319434752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4734130278526482569909119055269299277852825341563439121850918665740538614720022088600901834699492835408621583343342741135511490185565769901915744596139179079 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 16712343171807986745557364029577765156567374184166390098679325740499300384271996402353017915711475118778200791304368037002740864280765221049931602956145131520) * (1593813244992064165645347979505325809151399057785643586986477445650033987452697410807897368975780021550960616236149600696825109890057108025544319434752000000000000000000000 : Int) = (-2660976159925880616671778538231442871011385768317972811844868267100466036894965191899261603530598551483610549301112950550044981182652028024779832256763001279312628011803543 : Int) * 16712343171807986745557364029577765156567374184166390098679325740499300384271996402353017915711475118778200791304368037002740864280765221049931602956145131520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082E2LogY) * q11EdgeS002G031082E2LogP6) / ((1 : Rat) - (q11EdgeS002G031082E2LogY ^ 2))))) + ((q11EdgeS002G031082E2LogUp - q11EdgeS002G031082E2LogDown) / q11EdgeS002G031082E2LogDown)) + ((q11EdgeS002G031082E2LogK : Rat) * L2.lo)) = N3.frac (-2660976159925880616671778538231442871011385768317972811844868267100466036894965191899261603530598551483610549301112950550044981182652028024779832256763001279312628011803543) (1593813244992064165645347979505325809151399057785643586986477445650033987452697410807897368975780021550960616236149600696825109890057108025544319434752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1593813244992064165645347979505325809151399057785643586986477445650033987452697410807897368975780021550960616236149600696825109890057108025544319434752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1835707061872 : Int) * 1593813244992064165645347979505325809151399057785643586986477445650033987452697410807897368975780021550960616236149600696825109890057108025544319434752000000000000000000000 ≤ (-2660976159982866688499911524407581835636890353282995565002728933876580524183439252641419838890434997609381622117360795377929365989920037531516870044170515677134041357704297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1168682529974400389391454916358375972854776191986258380487336234059051681446622318406375352500897407010030974341652010981628645504147068417845019104767324249243327060246528 rfl
  have hInt115 : (-2660976159982866688499911524407581835636890353282995565002728933876580524183439252641419838890434997609381622117360795377929365989920037531516870044170515677134041357704297 : Int) * 1099511627776 < ((-1835707061872 : Int)+1) * 1593813244992064165645347979505325809151399057785643586986477445650033987452697410807897368975780021550960616236149600696825109890057108025544319434752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 425130715017663776253893063146949836296622865799385206499141211590982306006075092401522016474882614540929641894497589715196464385910039607699300329984675750756672939753471 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082E2LogY) * q11EdgeS002G031082E2LogP6) / ((1 : Rat) - (q11EdgeS002G031082E2LogY ^ 2))))) + ((q11EdgeS002G031082E2LogK : Rat) * L2.hi))) = N3.frac (-1835707061872) 1099511627776 := root129_rdn_cert (-1835707061872 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1593813244992064165645347979505325809151399057785643586986477445650033987452697410807897368975780021550960616236149600696825109890057108025544319434752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1835707061831 : Int)-1) * 1593813244992064165645347979505325809151399057785643586986477445650033987452697410807897368975780021550960616236149600696825109890057108025544319434752000000000000000000000 < (-2660976159925880616671778538231442871011385768317972811844868267100466036894965191899261603530598551483610549301112950550044981182652028024779832256763001279312628011803543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73001326602389505103794582313172067042277230036940917838600483143467193101825873947972566347177640298098732254690476880237418145746003416929832317465940349511894545989631 rfl
  have hInt119 : (-2660976159925880616671778538231442871011385768317972811844868267100466036894965191899261603530598551483610549301112950550044981182652028024779832256763001279312628011803543 : Int) * 1099511627776 ≤ (-1835707061831 : Int) * 1593813244992064165645347979505325809151399057785643586986477445650033987452697410807897368975780021550960616236149600696825109890057108025544319434752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1520811918389674660541553397192153742109121827748702669147876962506566794350871536859924802628602381252861883981459123816587691744311104608614487117286059650488105454010368 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082E2LogY) * q11EdgeS002G031082E2LogP6) / ((1 : Rat) - (q11EdgeS002G031082E2LogY ^ 2))))) + ((q11EdgeS002G031082E2LogUp - q11EdgeS002G031082E2LogDown) / q11EdgeS002G031082E2LogDown)) + ((q11EdgeS002G031082E2LogK : Rat) * L2.lo))) = N3.frac (-1835707061831) 1099511627776 := root129_rup_cert (-1835707061831 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G031082E2LogPositive.lo = N3.frac (-114731691367) (68719476736) := rfl
  have hBridge122 : q11EdgeS002G031082E2LogPositive.hi = N3.frac (-1835707061831) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1835707061872 : Int) * 68719476736 = (-114731691367 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082E2LogY) * q11EdgeS002G031082E2LogP6) / ((1 : Rat) - (q11EdgeS002G031082E2LogY ^ 2))))) + ((q11EdgeS002G031082E2LogK : Rat) * L2.hi))) = q11EdgeS002G031082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1835707061831 : Int) * 1099511627776 = (-1835707061831 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G031082E2LogY * q11EdgeS002G031082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082E2LogY) * q11EdgeS002G031082E2LogP6) / ((1 : Rat) - (q11EdgeS002G031082E2LogY ^ 2))))) + ((q11EdgeS002G031082E2LogUp - q11EdgeS002G031082E2LogDown) / q11EdgeS002G031082E2LogDown)) + ((q11EdgeS002G031082E2LogK : Rat) * L2.lo))) = q11EdgeS002G031082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G031082E2LogValue : QI := ⟨((-114731691367 : Rat) / 68719476736), ((-1835707061831 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G031082E2LogValue_exact : logI q11EdgeS002G031082E2LogArgument = q11EdgeS002G031082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G031082E2LogArgument q11EdgeS002G031082E2LogK q11EdgeS002G031082E2LogPositive q11EdgeS002G031082E2LogValue q11EdgeS002G031082E2LogK_exact q11EdgeS002G031082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082E2LogArgument = N3.frac (12230859758892886129076660378869514161) (64944177496557835733102512254025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64944177496557835733102512254025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64944177496557835733102512254024999999 rfl
  have hInt7 : (0 : Int) * 64944177496557835733102512254025000000 < (12230859758892886129076660378869514161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12230859758892886129076660378869514160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G031082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082E2LogPositive.lo = N3.frac (-114731691367) (68719476736) := rfl
  have hBridge10 : q11EdgeS002G031082E2LogPositive.hi = N3.frac (-1835707061831) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G031082E2LogValue.lo = N3.frac (-114731691367) (68719476736) := rfl
  have hBridge12 : q11EdgeS002G031082E2LogValue.hi = N3.frac (-1835707061831) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-114731691367 : Int) * 68719476736 = (-114731691367 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS002G031082E2LogPositive.lo = q11EdgeS002G031082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1835707061831 : Int) * 1099511627776 = (-1835707061831 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G031082E2LogPositive.hi = q11EdgeS002G031082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G031082E2AtanMagnitude : Rat := ((3124778905014781369 : Rat) / 1570546578000000000)
def q11EdgeS002G031082E2AtanReduced : Rat := ((1570546578000000000 : Rat) / 3124778905014781369)
def q11EdgeS002G031082E2AtanRatio : Rat := ((16314250985218631 : Rat) / 7820104388029562738)
def q11EdgeS002G031082E2AtanDown : Rat := ((71681063 : Rat) / 34359738368)
def q11EdgeS002G031082E2AtanUp : Rat := ((2293794017 : Rat) / 1099511627776)
def q11EdgeS002G031082E2AtanIndex : Nat := 2
theorem q11EdgeS002G031082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G031082E2AtanArgument = q11EdgeS002G031082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G031082E2AtanArgument = N3.frac (3124778905014781369) (1570546578000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt5 : (0 : Int) * 1570546578000000000 ≤ (3124778905014781369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3124778905014781369 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G031082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G031082E2AtanMagnitude = N3.frac (3124778905014781369) (1570546578000000000) := rfl
  have hInt8 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3124778905014781369 : Int) * 1570546578000000000 = (3124778905014781369 : Int) * 1570546578000000000 := rfl
  have hBridge11 : q11EdgeS002G031082E2AtanArgument = q11EdgeS002G031082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G031082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G031082E2AtanMagnitude = q11EdgeS002G031082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G031082E2AtanMagnitude = N3.frac (3124778905014781369) (1570546578000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt5 : (1 : Int) * 1570546578000000000 < (3124778905014781369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1554232327014781368 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G031082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3124778905014781369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3124778905014781369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1570546578000000000 * (3124778905014781369 : Int) = (1570546578000000000 : Int) * 1 * (3124778905014781369 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G031082E2AtanMagnitude) = N3.frac (1570546578000000000) (3124778905014781369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G031082E2AtanReduced = N3.frac (1570546578000000000) (3124778905014781369) := rfl
  have hInt14 : (3124778905014781369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3124778905014781369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1570546578000000000 : Int) * 3124778905014781369 = (1570546578000000000 : Int) * 3124778905014781369 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G031082E2AtanMagnitude) = q11EdgeS002G031082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G031082E2AtanIndex_exact : atIdx q11EdgeS002G031082E2AtanReduced = q11EdgeS002G031082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G031082E2AtanReduced = N3.frac (1570546578000000000) (3124778905014781369) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3124778905014781369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3124778905014781368 rfl
  have hInt12 : (1 : Int) * 3124778905014781369 ≤ (1570546578000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9439593718985218631 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G031082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3124778905014781369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3124778905014781368 rfl
  have hInt24 : (3 : Int) * 3124778905014781369 ≤ (1570546578000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3190035908955655893 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G031082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (3124778905014781369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3124778905014781368 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1570546578000000000 : Int) * 8 < (5 : Int) * 3124778905014781369 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3059521901073906844 rfl
  have hBridge37 : q11EdgeS002G031082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G031082E2AtanIndex]
theorem q11EdgeS002G031082E2AtanRatio_exact : (q11EdgeS002G031082E2AtanReduced - (q11EdgeS002G031082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G031082E2AtanReduced * ((q11EdgeS002G031082E2AtanIndex : Rat) / 4)) = q11EdgeS002G031082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G031082E2AtanReduced = N3.frac (1570546578000000000) (3124778905014781369) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G031082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G031082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G031082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G031082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3124778905014781369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6249557810029562738 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1570546578000000000 : Int) * 2 - (1 : Int) * 3124778905014781369) * (6249557810029562738 : Int) = (16314250985218631 : Int) * 3124778905014781369 * 2 := rfl
  have hBridge16 : (q11EdgeS002G031082E2AtanReduced - ((q11EdgeS002G031082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (16314250985218631) (6249557810029562738) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3124778905014781369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3124778905014781369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1570546578000000000 : Int) * (1 : Int) * (3124778905014781369 : Int) = (785273289000000000 : Int) * 3124778905014781369 * 2 := rfl
  have hBridge22 : (q11EdgeS002G031082E2AtanReduced * ((q11EdgeS002G031082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (785273289000000000) (3124778905014781369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3124778905014781369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3124778905014781369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3124778905014781369 + (785273289000000000 : Int) * 1) * (3124778905014781369 : Int) = (3910052194014781369 : Int) * 1 * 3124778905014781369 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G031082E2AtanReduced * ((q11EdgeS002G031082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3910052194014781369) (3124778905014781369) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6249557810029562738 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3124778905014781369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7820104388029562738 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3910052194014781369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (16314250985218631 : Int) * 3124778905014781369 * (7820104388029562738 : Int) = (16314250985218631 : Int) * 6249557810029562738 * (3910052194014781369 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082E2AtanReduced - ((q11EdgeS002G031082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082E2AtanReduced * ((q11EdgeS002G031082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (16314250985218631) (7820104388029562738) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G031082E2AtanRatio = N3.frac (16314250985218631) (7820104388029562738) := rfl
  have hInt35 : (7820104388029562738 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7820104388029562738 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (16314250985218631 : Int) * 7820104388029562738 = (16314250985218631 : Int) * 7820104388029562738 := rfl
  have hBridge38 : ((q11EdgeS002G031082E2AtanReduced - ((q11EdgeS002G031082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082E2AtanReduced * ((q11EdgeS002G031082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G031082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G031082E2AtanDown_exact : rdn q11EdgeS002G031082E2AtanRatio = q11EdgeS002G031082E2AtanDown := by
  have hBridge1 : q11EdgeS002G031082E2AtanRatio = N3.frac (16314250985218631) (7820104388029562738) := rfl
  have hInt2 : 0 < (7820104388029562738 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2293794016 : Int) * 7820104388029562738 ≤ (16314250985218631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6946395646531318848 rfl
  have hInt4 : (16314250985218631 : Int) * 1099511627776 < ((2293794016 : Int)+1) * 7820104388029562738 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 873708741498243889 rfl
  have hBridge5 : (rdn q11EdgeS002G031082E2AtanRatio) = N3.frac (2293794016) 1099511627776 := root129_rdn_cert (2293794016 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082E2AtanDown = N3.frac (71681063) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2293794016 : Int) * 34359738368 = (71681063 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G031082E2AtanRatio) = q11EdgeS002G031082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G031082E2AtanUp_exact : rup q11EdgeS002G031082E2AtanRatio = q11EdgeS002G031082E2AtanUp := by
  have hBridge1 : q11EdgeS002G031082E2AtanRatio = N3.frac (16314250985218631) (7820104388029562738) := rfl
  have hInt2 : 0 < (7820104388029562738 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2293794017 : Int)-1) * 7820104388029562738 < (16314250985218631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6946395646531318847 rfl
  have hInt4 : (16314250985218631 : Int) * 1099511627776 ≤ (2293794017 : Int) * 7820104388029562738 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 873708741498243890 rfl
  have hBridge5 : (rup q11EdgeS002G031082E2AtanRatio) = N3.frac (2293794017) 1099511627776 := root129_rup_cert (2293794017 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082E2AtanUp = N3.frac (2293794017) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2293794017 : Int) * 1099511627776 = (2293794017 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G031082E2AtanRatio) = q11EdgeS002G031082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G031082E2AtanH0 : Rat := ((7946961175488659091324263666870788539286452228943853687977310101881673276988515177854192793268840718237073717 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS002G031082E2AtanH1 : Rat := ((2243776711300135476523954639129361605874608858549147304422102992068314936044224678657147 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS002G031082E2AtanH2 : Rat := ((1140331113258234048100984344447149975927296646741006237585584659157 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS002G031082E2AtanH3 : Rat := ((137985393828941308309929378563328555412847455 : Rat) / (693 * 2 ^ 140))
def q11EdgeS002G031082E2AtanH4 : Rat := ((12986461584318389047943 : Rat) / (99 * 2 ^ 70))
def q11EdgeS002G031082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082E2AtanP1 : Rat := ((5138174792809969 : Rat) / (1 * 2 ^ 70))
def q11EdgeS002G031082E2AtanP2 : Rat := ((26400840201467767860858945780961 : Rat) / (1 * 2 ^ 140))
def q11EdgeS002G031082E2AtanP3 : Rat := ((135652131632185748360315845145920623190371200209 : Rat) / (1 * 2 ^ 210))
def q11EdgeS002G031082E2AtanP4 : Rat := ((697004363343436649492620067100601572486692099281550702190083521 : Rat) / (1 * 2 ^ 280))
def q11EdgeS002G031082E2AtanP5 : Rat := ((3581330250209806958244840058362547510916089255059498641625964680679002391420849 : Rat) / (1 * 2 ^ 350))
def q11EdgeS002G031082E2AtanP6 : Rat := ((18401500816355849305472020884112865274723248882437968278392060670206320517751214283015161643681 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS002G031082E2AtanH6_exact : hsum (-q11EdgeS002G031082E2AtanDown ^ 2) 6 0 = q11EdgeS002G031082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G031082E2AtanDown = N3.frac (71681063) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71681063 : Int) * (71681063 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5138174792809969 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E2AtanDown ^ 2) = (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) := pow_two q11EdgeS002G031082E2AtanDown
  have hBridge8 : (q11EdgeS002G031082E2AtanDown ^ 2) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082E2AtanDown ^ 2)) = N3.frac (-5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G031082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G031082E2AtanH5_exact : hsum (-q11EdgeS002G031082E2AtanDown ^ 2) 5 1 = q11EdgeS002G031082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G031082E2AtanDown = N3.frac (71681063) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71681063 : Int) * (71681063 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5138174792809969 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E2AtanDown ^ 2) = (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) := pow_two q11EdgeS002G031082E2AtanDown
  have hBridge8 : (q11EdgeS002G031082E2AtanDown ^ 2) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082E2AtanDown ^ 2)) = N3.frac (-5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5138174792809969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082E2AtanDown ^ 2)) * q11EdgeS002G031082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082E2AtanDown ^ 2)) * q11EdgeS002G031082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082E2AtanDown ^ 2)) * q11EdgeS002G031082E2AtanH6)) = q11EdgeS002G031082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082E2AtanDown ^ 2) 5 0 q11EdgeS002G031082E2AtanH6 q11EdgeS002G031082E2AtanH5 q11EdgeS002G031082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c8a6a5fd92282c62 : q11EdgeS002G031082E2AtanH4 = N3.frac (12986461584318389047943) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS002G031082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E2AtanH4_exact : hsum (-q11EdgeS002G031082E2AtanDown ^ 2) 4 2 = q11EdgeS002G031082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G031082E2AtanDown = N3.frac (71681063) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71681063 : Int) * (71681063 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5138174792809969 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E2AtanDown ^ 2) = (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) := pow_two q11EdgeS002G031082E2AtanDown
  have hBridge8 : (q11EdgeS002G031082E2AtanDown ^ 2) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082E2AtanDown ^ 2)) = N3.frac (-5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082E2AtanH4 = N3.frac (12986461584318389047943) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_c8a6a5fd92282c62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5138174792809969 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-5138174792809969 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082E2AtanDown ^ 2)) * q11EdgeS002G031082E2AtanH5) = N3.frac (-5138174792809969) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-5138174792809969 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12986461584318389047943 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082E2AtanDown ^ 2)) * q11EdgeS002G031082E2AtanH5)) = N3.frac (12986461584318389047943) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12986461584318389047943 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12986461584318389047943 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082E2AtanDown ^ 2)) * q11EdgeS002G031082E2AtanH5)) = q11EdgeS002G031082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082E2AtanDown ^ 2) 4 1 q11EdgeS002G031082E2AtanH5 q11EdgeS002G031082E2AtanH4 q11EdgeS002G031082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_445c382fb30705cd : q11EdgeS002G031082E2AtanH3 = N3.frac (137985393828941308309929378563328555412847455) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS002G031082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E2AtanH3_exact : hsum (-q11EdgeS002G031082E2AtanDown ^ 2) 3 3 = q11EdgeS002G031082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G031082E2AtanDown = N3.frac (71681063) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71681063 : Int) * (71681063 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5138174792809969 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E2AtanDown ^ 2) = (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) := pow_two q11EdgeS002G031082E2AtanDown
  have hBridge8 : (q11EdgeS002G031082E2AtanDown ^ 2) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082E2AtanDown ^ 2)) = N3.frac (-5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082E2AtanH3 = N3.frac (137985393828941308309929378563328555412847455) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_445c382fb30705cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082E2AtanH4 = N3.frac (12986461584318389047943) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_c8a6a5fd92282c62
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5138174792809969 : Int) * (12986461584318389047943 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-66726709560339760411178383311629343767 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082E2AtanDown ^ 2)) * q11EdgeS002G031082E2AtanH4) = N3.frac (-66726709560339760411178383311629343767) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-66726709560339760411178383311629343767 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137985393828941308309929378563328555412847455 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082E2AtanDown ^ 2)) * q11EdgeS002G031082E2AtanH4)) = N3.frac (137985393828941308309929378563328555412847455) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137985393828941308309929378563328555412847455 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137985393828941308309929378563328555412847455 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082E2AtanDown ^ 2)) * q11EdgeS002G031082E2AtanH4)) = q11EdgeS002G031082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082E2AtanDown ^ 2) 3 2 q11EdgeS002G031082E2AtanH4 q11EdgeS002G031082E2AtanH3 q11EdgeS002G031082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7df5a387cb3406f4 : q11EdgeS002G031082E2AtanH2 = N3.frac (1140331113258234048100984344447149975927296646741006237585584659157) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS002G031082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E2AtanH2_exact : hsum (-q11EdgeS002G031082E2AtanDown ^ 2) 2 4 = q11EdgeS002G031082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G031082E2AtanDown = N3.frac (71681063) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71681063 : Int) * (71681063 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5138174792809969 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E2AtanDown ^ 2) = (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) := pow_two q11EdgeS002G031082E2AtanDown
  have hBridge8 : (q11EdgeS002G031082E2AtanDown ^ 2) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082E2AtanDown ^ 2)) = N3.frac (-5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082E2AtanH2 = N3.frac (1140331113258234048100984344447149975927296646741006237585584659157) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_7df5a387cb3406f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082E2AtanH3 = N3.frac (137985393828941308309929378563328555412847455) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_445c382fb30705cd
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5138174792809969 : Int) * (137985393828941308309929378563328555412847455 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-708993072347822481859813018784805147861628612921543000278895 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082E2AtanDown ^ 2)) * q11EdgeS002G031082E2AtanH3) = N3.frac (-708993072347822481859813018784805147861628612921543000278895) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-708993072347822481859813018784805147861628612921543000278895 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1140331113258234048100984344447149975927296646741006237585584659157 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082E2AtanDown ^ 2)) * q11EdgeS002G031082E2AtanH3)) = N3.frac (1140331113258234048100984344447149975927296646741006237585584659157) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1140331113258234048100984344447149975927296646741006237585584659157 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1140331113258234048100984344447149975927296646741006237585584659157 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082E2AtanDown ^ 2)) * q11EdgeS002G031082E2AtanH3)) = q11EdgeS002G031082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082E2AtanDown ^ 2) 2 3 q11EdgeS002G031082E2AtanH3 q11EdgeS002G031082E2AtanH2 q11EdgeS002G031082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_04dad7fd68eefc1c : q11EdgeS002G031082E2AtanH1 = N3.frac (2243776711300135476523954639129361605874608858549147304422102992068314936044224678657147) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS002G031082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E2AtanH1_exact : hsum (-q11EdgeS002G031082E2AtanDown ^ 2) 1 5 = q11EdgeS002G031082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G031082E2AtanDown = N3.frac (71681063) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71681063 : Int) * (71681063 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5138174792809969 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E2AtanDown ^ 2) = (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) := pow_two q11EdgeS002G031082E2AtanDown
  have hBridge8 : (q11EdgeS002G031082E2AtanDown ^ 2) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082E2AtanDown ^ 2)) = N3.frac (-5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082E2AtanH1 = N3.frac (2243776711300135476523954639129361605874608858549147304422102992068314936044224678657147) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_04dad7fd68eefc1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082E2AtanH2 = N3.frac (1140331113258234048100984344447149975927296646741006237585584659157) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_7df5a387cb3406f4
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5138174792809969 : Int) * (1140331113258234048100984344447149975927296646741006237585584659157 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-5859220581600388023863251802731297371040556073842623740341180119513367791136736133 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082E2AtanDown ^ 2)) * q11EdgeS002G031082E2AtanH2) = N3.frac (-5859220581600388023863251802731297371040556073842623740341180119513367791136736133) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-5859220581600388023863251802731297371040556073842623740341180119513367791136736133 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2243776711300135476523954639129361605874608858549147304422102992068314936044224678657147 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082E2AtanDown ^ 2)) * q11EdgeS002G031082E2AtanH2)) = N3.frac (2243776711300135476523954639129361605874608858549147304422102992068314936044224678657147) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2243776711300135476523954639129361605874608858549147304422102992068314936044224678657147 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2243776711300135476523954639129361605874608858549147304422102992068314936044224678657147 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082E2AtanDown ^ 2)) * q11EdgeS002G031082E2AtanH2)) = q11EdgeS002G031082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082E2AtanDown ^ 2) 1 4 q11EdgeS002G031082E2AtanH2 q11EdgeS002G031082E2AtanH1 q11EdgeS002G031082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_99863d5a6802c989 : q11EdgeS002G031082E2AtanH0 = N3.frac (7946961175488659091324263666870788539286452228943853687977310101881673276988515177854192793268840718237073717) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS002G031082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E2AtanH0_exact : hsum (-q11EdgeS002G031082E2AtanDown ^ 2) 0 6 = q11EdgeS002G031082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G031082E2AtanDown = N3.frac (71681063) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71681063 : Int) * (71681063 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5138174792809969 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E2AtanDown ^ 2) = (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) := pow_two q11EdgeS002G031082E2AtanDown
  have hBridge8 : (q11EdgeS002G031082E2AtanDown ^ 2) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082E2AtanDown ^ 2)) = N3.frac (-5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082E2AtanH0 = N3.frac (7946961175488659091324263666870788539286452228943853687977310101881673276988515177854192793268840718237073717) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_99863d5a6802c989
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082E2AtanH1 = N3.frac (2243776711300135476523954639129361605874608858549147304422102992068314936044224678657147) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_04dad7fd68eefc1c
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5138174792809969 : Int) * (2243776711300135476523954639129361605874608858549147304422102992068314936044224678657147 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-11528916938696407230735350942710573645458524240405773435226594014488658084682108421493257744785674698443 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082E2AtanDown ^ 2)) * q11EdgeS002G031082E2AtanH1) = N3.frac (-11528916938696407230735350942710573645458524240405773435226594014488658084682108421493257744785674698443) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-11528916938696407230735350942710573645458524240405773435226594014488658084682108421493257744785674698443 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7946961175488659091324263666870788539286452228943853687977310101881673276988515177854192793268840718237073717 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082E2AtanDown ^ 2)) * q11EdgeS002G031082E2AtanH1)) = N3.frac (7946961175488659091324263666870788539286452228943853687977310101881673276988515177854192793268840718237073717) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7946961175488659091324263666870788539286452228943853687977310101881673276988515177854192793268840718237073717 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7946961175488659091324263666870788539286452228943853687977310101881673276988515177854192793268840718237073717 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082E2AtanDown ^ 2)) * q11EdgeS002G031082E2AtanH1)) = q11EdgeS002G031082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082E2AtanDown ^ 2) 0 5 q11EdgeS002G031082E2AtanH1 q11EdgeS002G031082E2AtanH0 q11EdgeS002G031082E2AtanH1_exact hBridge33
theorem q11EdgeS002G031082E2AtanP0_exact : (q11EdgeS002G031082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G031082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G031082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_daa6596e6583ee81 : q11EdgeS002G031082E2AtanP1 = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS002G031082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E2AtanP1_exact : (q11EdgeS002G031082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G031082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G031082E2AtanP1 = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_daa6596e6583ee81
  have hBridge2 : q11EdgeS002G031082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082E2AtanDown = N3.frac (71681063) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71681063 : Int) * (71681063 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5138174792809969 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E2AtanDown ^ 2) = (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) := pow_two q11EdgeS002G031082E2AtanDown
  have hBridge10 : (q11EdgeS002G031082E2AtanDown ^ 2) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5138174792809969 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5138174792809969 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082E2AtanP0 * (q11EdgeS002G031082E2AtanDown ^ 2)) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5138174792809969 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (5138174792809969 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082E2AtanP0 * (q11EdgeS002G031082E2AtanDown ^ 2)) = q11EdgeS002G031082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E2AtanDown ^ 2) 0 q11EdgeS002G031082E2AtanP0 q11EdgeS002G031082E2AtanP1 q11EdgeS002G031082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ffb3b0af0abfb31a : q11EdgeS002G031082E2AtanP2 = N3.frac (26400840201467767860858945780961) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS002G031082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E2AtanP2_exact : (q11EdgeS002G031082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G031082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G031082E2AtanP2 = N3.frac (26400840201467767860858945780961) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_ffb3b0af0abfb31a
  have hBridge2 : q11EdgeS002G031082E2AtanP1 = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_daa6596e6583ee81
  have hBridge3 : q11EdgeS002G031082E2AtanDown = N3.frac (71681063) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71681063 : Int) * (71681063 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5138174792809969 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E2AtanDown ^ 2) = (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) := pow_two q11EdgeS002G031082E2AtanDown
  have hBridge10 : (q11EdgeS002G031082E2AtanDown ^ 2) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5138174792809969 : Int) * (5138174792809969 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (26400840201467767860858945780961 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082E2AtanP1 * (q11EdgeS002G031082E2AtanDown ^ 2)) = N3.frac (26400840201467767860858945780961) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26400840201467767860858945780961 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (26400840201467767860858945780961 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082E2AtanP1 * (q11EdgeS002G031082E2AtanDown ^ 2)) = q11EdgeS002G031082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E2AtanDown ^ 2) 1 q11EdgeS002G031082E2AtanP1 q11EdgeS002G031082E2AtanP2 q11EdgeS002G031082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a20b7f5e83d3b4c9 : q11EdgeS002G031082E2AtanP3 = N3.frac (135652131632185748360315845145920623190371200209) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS002G031082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E2AtanP3_exact : (q11EdgeS002G031082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G031082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G031082E2AtanP3 = N3.frac (135652131632185748360315845145920623190371200209) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_a20b7f5e83d3b4c9
  have hBridge2 : q11EdgeS002G031082E2AtanP2 = N3.frac (26400840201467767860858945780961) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_ffb3b0af0abfb31a
  have hBridge3 : q11EdgeS002G031082E2AtanDown = N3.frac (71681063) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71681063 : Int) * (71681063 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5138174792809969 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E2AtanDown ^ 2) = (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) := pow_two q11EdgeS002G031082E2AtanDown
  have hBridge10 : (q11EdgeS002G031082E2AtanDown ^ 2) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26400840201467767860858945780961 : Int) * (5138174792809969 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (135652131632185748360315845145920623190371200209 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082E2AtanP2 * (q11EdgeS002G031082E2AtanDown ^ 2)) = N3.frac (135652131632185748360315845145920623190371200209) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135652131632185748360315845145920623190371200209 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (135652131632185748360315845145920623190371200209 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082E2AtanP2 * (q11EdgeS002G031082E2AtanDown ^ 2)) = q11EdgeS002G031082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E2AtanDown ^ 2) 2 q11EdgeS002G031082E2AtanP2 q11EdgeS002G031082E2AtanP3 q11EdgeS002G031082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2be5294dddf3db95 : q11EdgeS002G031082E2AtanP4 = N3.frac (697004363343436649492620067100601572486692099281550702190083521) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS002G031082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E2AtanP4_exact : (q11EdgeS002G031082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G031082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G031082E2AtanP4 = N3.frac (697004363343436649492620067100601572486692099281550702190083521) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_2be5294dddf3db95
  have hBridge2 : q11EdgeS002G031082E2AtanP3 = N3.frac (135652131632185748360315845145920623190371200209) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_a20b7f5e83d3b4c9
  have hBridge3 : q11EdgeS002G031082E2AtanDown = N3.frac (71681063) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71681063 : Int) * (71681063 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5138174792809969 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E2AtanDown ^ 2) = (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) := pow_two q11EdgeS002G031082E2AtanDown
  have hBridge10 : (q11EdgeS002G031082E2AtanDown ^ 2) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (135652131632185748360315845145920623190371200209 : Int) * (5138174792809969 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (697004363343436649492620067100601572486692099281550702190083521 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082E2AtanP3 * (q11EdgeS002G031082E2AtanDown ^ 2)) = N3.frac (697004363343436649492620067100601572486692099281550702190083521) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (697004363343436649492620067100601572486692099281550702190083521 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (697004363343436649492620067100601572486692099281550702190083521 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082E2AtanP3 * (q11EdgeS002G031082E2AtanDown ^ 2)) = q11EdgeS002G031082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E2AtanDown ^ 2) 3 q11EdgeS002G031082E2AtanP3 q11EdgeS002G031082E2AtanP4 q11EdgeS002G031082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4b2578dadf925d57 : q11EdgeS002G031082E2AtanP5 = N3.frac (3581330250209806958244840058362547510916089255059498641625964680679002391420849) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS002G031082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E2AtanP5_exact : (q11EdgeS002G031082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G031082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G031082E2AtanP5 = N3.frac (3581330250209806958244840058362547510916089255059498641625964680679002391420849) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_4b2578dadf925d57
  have hBridge2 : q11EdgeS002G031082E2AtanP4 = N3.frac (697004363343436649492620067100601572486692099281550702190083521) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_2be5294dddf3db95
  have hBridge3 : q11EdgeS002G031082E2AtanDown = N3.frac (71681063) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71681063 : Int) * (71681063 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5138174792809969 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E2AtanDown ^ 2) = (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) := pow_two q11EdgeS002G031082E2AtanDown
  have hBridge10 : (q11EdgeS002G031082E2AtanDown ^ 2) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (697004363343436649492620067100601572486692099281550702190083521 : Int) * (5138174792809969 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (3581330250209806958244840058362547510916089255059498641625964680679002391420849 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082E2AtanP4 * (q11EdgeS002G031082E2AtanDown ^ 2)) = N3.frac (3581330250209806958244840058362547510916089255059498641625964680679002391420849) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3581330250209806958244840058362547510916089255059498641625964680679002391420849 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (3581330250209806958244840058362547510916089255059498641625964680679002391420849 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082E2AtanP4 * (q11EdgeS002G031082E2AtanDown ^ 2)) = q11EdgeS002G031082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E2AtanDown ^ 2) 4 q11EdgeS002G031082E2AtanP4 q11EdgeS002G031082E2AtanP5 q11EdgeS002G031082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_25b49498471eaa82 : q11EdgeS002G031082E2AtanP6 = N3.frac (18401500816355849305472020884112865274723248882437968278392060670206320517751214283015161643681) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS002G031082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E2AtanP6_exact : (q11EdgeS002G031082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G031082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G031082E2AtanP6 = N3.frac (18401500816355849305472020884112865274723248882437968278392060670206320517751214283015161643681) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_25b49498471eaa82
  have hBridge2 : q11EdgeS002G031082E2AtanP5 = N3.frac (3581330250209806958244840058362547510916089255059498641625964680679002391420849) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_4b2578dadf925d57
  have hBridge3 : q11EdgeS002G031082E2AtanDown = N3.frac (71681063) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71681063 : Int) * (71681063 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5138174792809969 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E2AtanDown ^ 2) = (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanDown) := pow_two q11EdgeS002G031082E2AtanDown
  have hBridge10 : (q11EdgeS002G031082E2AtanDown ^ 2) = N3.frac (5138174792809969) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3581330250209806958244840058362547510916089255059498641625964680679002391420849 : Int) * (5138174792809969 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (18401500816355849305472020884112865274723248882437968278392060670206320517751214283015161643681 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082E2AtanP5 * (q11EdgeS002G031082E2AtanDown ^ 2)) = N3.frac (18401500816355849305472020884112865274723248882437968278392060670206320517751214283015161643681) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18401500816355849305472020884112865274723248882437968278392060670206320517751214283015161643681 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (18401500816355849305472020884112865274723248882437968278392060670206320517751214283015161643681 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082E2AtanP5 * (q11EdgeS002G031082E2AtanDown ^ 2)) = q11EdgeS002G031082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E2AtanDown ^ 2) 5 q11EdgeS002G031082E2AtanP5 q11EdgeS002G031082E2AtanP6 q11EdgeS002G031082E2AtanP5_exact hBridge19
def q11EdgeS002G031082E2AtanSeries : QI := ⟨((8742760414254050530695203440430924417026815877447423214623326801407844205634058454315860932815486120294735774100971615726532762286489854657 : Rat) / (45045 * 2 ^ 455)), ((8742760418065540593307267202323928764411081258511042673911444842981765278365525586733627883200807496388312910507465899227679370320335347007 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS002G031082E2AtanShifted : QI := ⟨((186136893696093749187513969983760126549249094236772150602324899209433724097554881599102938056663334803126422104948208114920565580158587850432492399582625009 : Rat) / (4295825958251953125 * 2 ^ 455)), ((37227378739291448241181742235218052431062548008037717940962167823556560494330542513653853482995150683054384389880210998961987275360376451663647994394945283 : Rat) / (859165191650390625 * 2 ^ 455))⟩
def q11EdgeS002G031082E2AtanPositive : QI := ⟨((88330675765678198090913254473020464263899242681236704571212174104620827920266959848335101671057072777039499165311376379479163472207383088688167962980669693 : Rat) / (859165191650390625 * 2 ^ 455)), ((441653378828754482474959332059379210611155213880395565245287519360418076497489498254182407582559452996380366024977104254011539951244312633615165642322363151 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS002G031082E2AtanValue : QI := ⟨((607514549101 : Rat) / 549755813888), ((303757274551 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ed0eb5cd4eb0d74b : q11EdgeS002G031082E2AtanSeries.lo = N3.frac (8742760414254050530695203440430924417026815877447423214623326801407844205634058454315860932815486120294735774100971615726532762286489854657) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G031082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0aee8da5ff08988 : q11EdgeS002G031082E2AtanSeries.hi = N3.frac (8742760418065540593307267202323928764411081258511042673911444842981765278365525586733627883200807496388312910507465899227679370320335347007) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G031082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E2AtanSeries_exact : atser q11EdgeS002G031082E2AtanRatio = q11EdgeS002G031082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G031082E2AtanRatio q11EdgeS002G031082E2AtanDown q11EdgeS002G031082E2AtanUp q11EdgeS002G031082E2AtanH0 q11EdgeS002G031082E2AtanP6 q11EdgeS002G031082E2AtanSeries
    q11EdgeS002G031082E2AtanDown_exact q11EdgeS002G031082E2AtanUp_exact q11EdgeS002G031082E2AtanH0_exact q11EdgeS002G031082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082E2AtanDown = N3.frac (71681063) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G031082E2AtanUp = N3.frac (2293794017) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G031082E2AtanH0 = N3.frac (7946961175488659091324263666870788539286452228943853687977310101881673276988515177854192793268840718237073717) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_99863d5a6802c989
  have hBridge7 : q11EdgeS002G031082E2AtanP6 = N3.frac (18401500816355849305472020884112865274723248882437968278392060670206320517751214283015161643681) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_25b49498471eaa82
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (71681063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71681063 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G031082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (71681063 : Int) * (7946961175488659091324263666870788539286452228943853687977310101881673276988515177854192793268840718237073717 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (569646624678756628110737297333576006144270157269414799670683907983516640713230206740222598428449747460916930043921171 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanH0) = N3.frac (569646624678756628110737297333576006144270157269414799670683907983516640713230206740222598428449747460916930043921171) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (71681063 : Int) * (18401500816355849305472020884112865274723248882437968278392060670206320517751214283015161643681 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (1319039139311755064484046173731409994867949510706715597755422839600881484031117409347309631735881312903 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanP6) = N3.frac (1319039139311755064484046173731409994867949510706715597755422839600881484031117409347309631735881312903) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1319039139311755064484046173731409994867949510706715597755422839600881484031117409347309631735881312903 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (1319039139311755064484046173731409994867949510706715597755422839600881484031117409347309631735881312903 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanP6) / (13 : Rat)) = N3.frac (1319039139311755064484046173731409994867949510706715597755422839600881484031117409347309631735881312903) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((569646624678756628110737297333576006144270157269414799670683907983516640713230206740222598428449747460916930043921171 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (1319039139311755064484046173731409994867949510706715597755422839600881484031117409347309631735881312903 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (8742760414254050530695203440430924417026815877447423214623326801407844205634058454315860932815486120294735774100971615726532762286489854657 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanH0) - ((q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanP6) / (13 : Rat))) = N3.frac (8742760414254050530695203440430924417026815877447423214623326801407844205634058454315860932815486120294735774100971615726532762286489854657) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((569646624678756628110737297333576006144270157269414799670683907983516640713230206740222598428449747460916930043921171 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (1319039139311755064484046173731409994867949510706715597755422839600881484031117409347309631735881312903 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (8742760414254050530695203440430933557968051307910020089063310760079108640524167651854953377895764554403420109744618392582280691943988272447 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanH0) + ((q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanP6) / (13 : Rat))) = N3.frac (8742760414254050530695203440430933557968051307910020089063310760079108640524167651854953377895764554403420109744618392582280691943988272447) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2293794017 : Int) * 34359738368 - (71681063 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS002G031082E2AtanUp - q11EdgeS002G031082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8742760414254050530695203440430933557968051307910020089063310760079108640524167651854953377895764554403420109744618392582280691943988272447 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (8742760418065540593307267202323928764411081258511042673911444842981765278365525586733627883200807496388312910507465899227679370320335347007 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanH0) + ((q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G031082E2AtanUp - q11EdgeS002G031082E2AtanDown)) = N3.frac (8742760418065540593307267202323928764411081258511042673911444842981765278365525586733627883200807496388312910507465899227679370320335347007) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G031082E2AtanSeries.lo = N3.frac (8742760414254050530695203440430924417026815877447423214623326801407844205634058454315860932815486120294735774100971615726532762286489854657) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ed0eb5cd4eb0d74b
  have hBridge52 : q11EdgeS002G031082E2AtanSeries.hi = N3.frac (8742760418065540593307267202323928764411081258511042673911444842981765278365525586733627883200807496388312910507465899227679370320335347007) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b0aee8da5ff08988
  have hInt53 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8742760414254050530695203440430924417026815877447423214623326801407844205634058454315860932815486120294735774100971615726532762286489854657 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (8742760414254050530695203440430924417026815877447423214623326801407844205634058454315860932815486120294735774100971615726532762286489854657 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanH0) - ((q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanP6) / (13 : Rat))) = q11EdgeS002G031082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8742760418065540593307267202323928764411081258511042673911444842981765278365525586733627883200807496388312910507465899227679370320335347007 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (8742760418065540593307267202323928764411081258511042673911444842981765278365525586733627883200807496388312910507465899227679370320335347007 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanH0) + ((q11EdgeS002G031082E2AtanDown * q11EdgeS002G031082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G031082E2AtanUp - q11EdgeS002G031082E2AtanDown)) = q11EdgeS002G031082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a9ea65a9186af857 : q11EdgeS002G031082E2AtanShifted.lo = N3.frac (186136893696093749187513969983760126549249094236772150602324899209433724097554881599102938056663334803126422104948208114920565580158587850432492399582625009) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G031082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d3446c1cbdd1b2cd : q11EdgeS002G031082E2AtanShifted.hi = N3.frac (37227378739291448241181742235218052431062548008037717940962167823556560494330542513653853482995150683054384389880210998961987275360376451663647994394945283) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G031082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E2AtanShifted_exact : atanS q11EdgeS002G031082E2AtanReduced = q11EdgeS002G031082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G031082E2AtanReduced q11EdgeS002G031082E2AtanRatio q11EdgeS002G031082E2AtanIndex q11EdgeS002G031082E2AtanSeries q11EdgeS002G031082E2AtanShifted
    q11EdgeS002G031082E2AtanIndex_exact q11EdgeS002G031082E2AtanRatio_exact q11EdgeS002G031082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G031082E2AtanSeries.lo = N3.frac (8742760414254050530695203440430924417026815877447423214623326801407844205634058454315860932815486120294735774100971615726532762286489854657) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ed0eb5cd4eb0d74b
  have hBridge9 : q11EdgeS002G031082E2AtanSeries.hi = N3.frac (8742760418065540593307267202323928764411081258511042673911444842981765278365525586733627883200807496388312910507465899227679370320335347007) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b0aee8da5ff08988
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (8742760414254050530695203440430924417026815877447423214623326801407844205634058454315860932815486120294735774100971615726532762286489854657 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (186136893696093749187513969983760126549249094236772150602324899209433724097554881599102938056663334803126422104948208114920565580158587850432492399582625009 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G031082E2AtanSeries.lo) = N3.frac (186136893696093749187513969983760126549249094236772150602324899209433724097554881599102938056663334803126422104948208114920565580158587850432492399582625009) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (8742760418065540593307267202323928764411081258511042673911444842981765278365525586733627883200807496388312910507465899227679370320335347007 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (37227378739291448241181742235218052431062548008037717940962167823556560494330542513653853482995150683054384389880210998961987275360376451663647994394945283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G031082E2AtanSeries.hi) = N3.frac (37227378739291448241181742235218052431062548008037717940962167823556560494330542513653853482995150683054384389880210998961987275360376451663647994394945283) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G031082E2AtanShifted.lo = N3.frac (186136893696093749187513969983760126549249094236772150602324899209433724097554881599102938056663334803126422104948208114920565580158587850432492399582625009) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a9ea65a9186af857
  have hBridge21 : q11EdgeS002G031082E2AtanShifted.hi = N3.frac (37227378739291448241181742235218052431062548008037717940962167823556560494330542513653853482995150683054384389880210998961987275360376451663647994394945283) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d3446c1cbdd1b2cd
  have hInt22 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (186136893696093749187513969983760126549249094236772150602324899209433724097554881599102938056663334803126422104948208114920565580158587850432492399582625009 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (186136893696093749187513969983760126549249094236772150602324899209433724097554881599102938056663334803126422104948208114920565580158587850432492399582625009 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G031082E2AtanSeries.lo) = q11EdgeS002G031082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (37227378739291448241181742235218052431062548008037717940962167823556560494330542513653853482995150683054384389880210998961987275360376451663647994394945283 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (37227378739291448241181742235218052431062548008037717940962167823556560494330542513653853482995150683054384389880210998961987275360376451663647994394945283 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G031082E2AtanSeries.hi) = q11EdgeS002G031082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G031082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_782db0104fce1a9d : q11EdgeS002G031082E2AtanPositive.lo = N3.frac (88330675765678198090913254473020464263899242681236704571212174104620827920266959848335101671057072777039499165311376379479163472207383088688167962980669693) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G031082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b83f2d56bae4f964 : q11EdgeS002G031082E2AtanPositive.hi = N3.frac (441653378828754482474959332059379210611155213880395565245287519360418076497489498254182407582559452996380366024977104254011539951244312633615165642322363151) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G031082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E2AtanPositive_exact : atanP q11EdgeS002G031082E2AtanMagnitude = q11EdgeS002G031082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G031082E2AtanMagnitude q11EdgeS002G031082E2AtanReduced q11EdgeS002G031082E2AtanShifted q11EdgeS002G031082E2AtanPositive
    q11EdgeS002G031082E2AtanReduced_exact q11EdgeS002G031082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082E2AtanMagnitude = N3.frac (3124778905014781369) (1570546578000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt7 : (1 : Int) * 1570546578000000000 < (3124778905014781369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1554232327014781368 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G031082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G031082E2AtanShifted.lo = N3.frac (186136893696093749187513969983760126549249094236772150602324899209433724097554881599102938056663334803126422104948208114920565580158587850432492399582625009) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a9ea65a9186af857
  have hBridge24 : q11EdgeS002G031082E2AtanShifted.hi = N3.frac (37227378739291448241181742235218052431062548008037717940962167823556560494330542513653853482995150683054384389880210998961987275360376451663647994394945283) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d3446c1cbdd1b2cd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) - (37227378739291448241181742235218052431062548008037717940962167823556560494330542513653853482995150683054384389880210998961987275360376451663647994394945283 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (88330675765678198090913254473020464263899242681236704571212174104620827920266959848335101671057072777039499165311376379479163472207383088688167962980669693 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082E2AtanShifted.hi) = N3.frac (88330675765678198090913254473020464263899242681236704571212174104620827920266959848335101671057072777039499165311376379479163472207383088688167962980669693) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) - (186136893696093749187513969983760126549249094236772150602324899209433724097554881599102938056663334803126422104948208114920565580158587850432492399582625009 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (441653378828754482474959332059379210611155213880395565245287519360418076497489498254182407582559452996380366024977104254011539951244312633615165642322363151 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082E2AtanShifted.lo) = N3.frac (441653378828754482474959332059379210611155213880395565245287519360418076497489498254182407582559452996380366024977104254011539951244312633615165642322363151) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G031082E2AtanPositive.lo = N3.frac (88330675765678198090913254473020464263899242681236704571212174104620827920266959848335101671057072777039499165311376379479163472207383088688167962980669693) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_782db0104fce1a9d
  have hBridge46 : q11EdgeS002G031082E2AtanPositive.hi = N3.frac (441653378828754482474959332059379210611155213880395565245287519360418076497489498254182407582559452996380366024977104254011539951244312633615165642322363151) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b83f2d56bae4f964
  have hInt47 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (88330675765678198090913254473020464263899242681236704571212174104620827920266959848335101671057072777039499165311376379479163472207383088688167962980669693 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (88330675765678198090913254473020464263899242681236704571212174104620827920266959848335101671057072777039499165311376379479163472207383088688167962980669693 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082E2AtanShifted.hi) = q11EdgeS002G031082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (441653378828754482474959332059379210611155213880395565245287519360418076497489498254182407582559452996380366024977104254011539951244312633615165642322363151 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (441653378828754482474959332059379210611155213880395565245287519360418076497489498254182407582559452996380366024977104254011539951244312633615165642322363151 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082E2AtanShifted.lo) = q11EdgeS002G031082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G031082E2AtanValue_exact : atanI q11EdgeS002G031082E2AtanArgument = q11EdgeS002G031082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G031082E2AtanArgument q11EdgeS002G031082E2AtanMagnitude q11EdgeS002G031082E2AtanPositive q11EdgeS002G031082E2AtanValue
    q11EdgeS002G031082E2AtanMagnitude_exact q11EdgeS002G031082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082E2AtanArgument = N3.frac (3124778905014781369) (1570546578000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt7 : (0 : Int) * 1570546578000000000 ≤ (3124778905014781369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3124778905014781369 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G031082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082E2AtanPositive.lo = N3.frac (88330675765678198090913254473020464263899242681236704571212174104620827920266959848335101671057072777039499165311376379479163472207383088688167962980669693) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_782db0104fce1a9d
  have hBridge10 : q11EdgeS002G031082E2AtanPositive.hi = N3.frac (441653378828754482474959332059379210611155213880395565245287519360418076497489498254182407582559452996380366024977104254011539951244312633615165642322363151) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b83f2d56bae4f964
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1215029098202 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) ≤ (88330675765678198090913254473020464263899242681236704571212174104620827920266959848335101671057072777039499165311376379479163472207383088688167962980669693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 45482254320863134559225843954662202806570639720681464815367452074641101360025310723629459058434090955421915158917515199251282166425227048170242973020192768 rfl
  have hInt13 : (88330675765678198090913254473020464263899242681236704571212174104620827920266959848335101671057072777039499165311376379479163472207383088688167962980669693 : Int) * 1099511627776 < ((1215029098202 : Int)+1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 34450485757007012864588342877161928663057717437912876066907269658981693398441509237865355100260928113632156583646596092291848034651304151829757026979807231 rfl
  have hBridge14 : (rdn q11EdgeS002G031082E2AtanPositive.lo) = N3.frac (1215029098202) 1099511627776 := root129_rdn_cert (1215029098202 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1215029098204 : Int)-1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) < (441653378828754482474959332059379210611155213880395565245287519360418076497489498254182407582559452996380366024977104254011539951244312633615165642322363151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 227411274240924987464577741943921587606750051170540448578048215927089719360593005621203518443050016104578004080186927211931041831485102949730105083010482175 rfl
  have hInt17 : (441653378828754482474959332059379210611155213880395565245287519360418076497489498254182407582559452996380366024977104254011539951244312633615165642322363151 : Int) * 1099511627776 ≤ (1215029098204 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 172252426148425749654493192215199069741391734622431255833325392741024254431741094186270552350425079240692354632633629245784609173897553050269894916989517824 rfl
  have hBridge18 : (rup q11EdgeS002G031082E2AtanPositive.hi) = N3.frac (1215029098204) 1099511627776 := root129_rup_cert (1215029098204 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G031082E2AtanValue.lo = N3.frac (607514549101) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G031082E2AtanValue.hi = N3.frac (303757274551) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1215029098202 : Int) * 549755813888 = (607514549101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G031082E2AtanPositive.lo) = q11EdgeS002G031082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1215029098204 : Int) * 274877906944 = (303757274551 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G031082E2AtanPositive.hi) = q11EdgeS002G031082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G031082E2 : EV := ⟨⟨((-545436417913 : Rat) / 1099511627776), ((-34089776119 : Rat) / 68719476736)⟩, ⟨((-114731691367 : Rat) / 137438953472), ((-1835707061831 : Rat) / 2199023255552)⟩, ⟨((607514549101 : Rat) / 549755813888), ((303757274551 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G031082E2AtU_exact : edge q11EdgeS002G031082E2U q11EdgeS002G031082Y = q11EdgeS002G031082E2 := by
  refine q11Edge082_exact q11EdgeS002G031082E2U q11EdgeS002G031082Y q11EdgeS002G031082E2LogArgument q11EdgeS002G031082E2AtanArgument q11EdgeS002G031082E2LogValue q11EdgeS002G031082E2AtanValue q11EdgeS002G031082E2
    q11EdgeS002G031082E2LogArgument_exact q11EdgeS002G031082E2AtanArgument_exact q11EdgeS002G031082E2LogValue_exact q11EdgeS002G031082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082E2U = N3.frac (3124778905014781369) (8058795039989405000) := rfl
  have hBridge5 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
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
  have hInt17 : 0 < (8058795039989405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8058795039989404999 rfl
  have hInt18 : (0 : Int) * 8058795039989405000 ≤ (3124778905014781369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3124778905014781369 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G031082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1611759007997881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1611759007997880 rfl
  have hInt22 : (0 : Int) * 1611759007997881 ≤ (314109315600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314109315600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G031082E2LogValue.lo = N3.frac (-114731691367) (68719476736) := rfl
  have hBridge25 : q11EdgeS002G031082E2LogValue.hi = N3.frac (-1835707061831) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-114731691367 : Int) * (137438953472 : Int) = (-114731691367 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E2LogValue.lo) = N3.frac (-114731691367) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1835707061831 : Int) * (2199023255552 : Int) = (-1835707061831 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E2LogValue.hi) = N3.frac (-1835707061831) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G031082E2AtanValue.lo = N3.frac (607514549101) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G031082E2AtanValue.hi = N3.frac (303757274551) (274877906944) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-114731691367 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-252170644839 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E2LogValue.lo) - (1 : Rat)) = N3.frac (-252170644839) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1107592356541488213167964160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3124778905014781369 : Int) * (-252170644839 : Int) * (1107592356541488213167964160000 : Int) = (-787977511456881748647333204591 : Int) * 8058795039989405000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS002G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E2LogValue.lo) - (1 : Rat))) = N3.frac (-787977511456881748647333204591) (1107592356541488213167964160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6922452228384301332299776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (314109315600000 : Int) * (607514549101 : Int) * (6922452228384301332299776 : Int) = (1490827962774669572465625 : Int) * 1611759007997881 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G031082Y * q11EdgeS002G031082E2AtanValue.lo) = N3.frac (1490827962774669572465625) (6922452228384301332299776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1107592356541488213167964160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6922452228384301332299776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1107592356541488213167964160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-787977511456881748647333204591 : Int) * 6922452228384301332299776 + (1490827962774669572465625 : Int) * 1107592356541488213167964160000) * (1107592356541488213167964160000 : Int) = (-549445037412934617052833204591 : Int) * 1107592356541488213167964160000 * 6922452228384301332299776 := rfl
  have hBridge57 : ((q11EdgeS002G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082E2AtanValue.lo)) = N3.frac (-549445037412934617052833204591) (1107592356541488213167964160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1835707061831 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4034730317383 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4034730317383) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3124778905014781369 : Int) * (-4034730317383 : Int) * (17721477704663811410687426560000 : Int) = (-12607640183181992043251725237327 : Int) * 8058795039989405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E2LogValue.hi) - (1 : Rat))) = N3.frac (-12607640183181992043251725237327) (17721477704663811410687426560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (3461226114192150666149888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (314109315600000 : Int) * (303757274551 : Int) * (3461226114192150666149888 : Int) = (745413981388561775746875 : Int) * 1611759007997881 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G031082Y * q11EdgeS002G031082E2AtanValue.hi) = N3.frac (745413981388561775746875) (3461226114192150666149888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (3461226114192150666149888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-12607640183181992043251725237327 : Int) * 3461226114192150666149888 + (745413981388561775746875 : Int) * 17721477704663811410687426560000) * (17721477704663811410687426560000 : Int) = (-8791120598472555751427725237327 : Int) * 17721477704663811410687426560000 * 3461226114192150666149888 := rfl
  have hBridge77 : ((q11EdgeS002G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082E2AtanValue.hi)) = N3.frac (-8791120598472555751427725237327) (17721477704663811410687426560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1107592356541488213167964160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-545436417913 : Int) * 1107592356541488213167964160000 ≤ (-549445037412934617052833204591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 466703687625484664693151760384 rfl
  have hInt80 : (-549445037412934617052833204591 : Int) * 1099511627776 < ((-545436417913 : Int)+1) * 1107592356541488213167964160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 640888668916003548474812399615 rfl
  have hBridge81 : (rdn ((q11EdgeS002G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082E2AtanValue.lo))) = N3.frac (-545436417913) 1099511627776 := root129_rdn_cert (-545436417913 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17721477704663811410687426560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-545436417904 : Int)-1) * 17721477704663811410687426560000 < (-8791120598472555751427725237327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13467734614605764798870871605247 rfl
  have hInt84 : (-8791120598472555751427725237327 : Int) * 1099511627776 ≤ (-545436417904 : Int) * 17721477704663811410687426560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4253743090058046611816554954752 rfl
  have hBridge85 : (rup ((q11EdgeS002G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082E2AtanValue.hi))) = N3.frac (-545436417904) 1099511627776 := root129_rup_cert (-545436417904 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G031082E2.g.lo = N3.frac (-545436417913) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-545436417913 : Int) * 1099511627776 = (-545436417913 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082E2AtanValue.lo))) = q11EdgeS002G031082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G031082E2.g.hi = N3.frac (-34089776119) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-545436417904 : Int) * 68719476736 = (-34089776119 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082E2AtanValue.hi))) = q11EdgeS002G031082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G031082E2.l.lo = N3.frac (-114731691367) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-114731691367 : Int) * 137438953472 = (-114731691367 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E2LogValue.lo) = q11EdgeS002G031082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G031082E2.l.hi = N3.frac (-1835707061831) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1835707061831 : Int) * 2199023255552 = (-1835707061831 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E2LogValue.hi) = q11EdgeS002G031082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G031082E2.a.lo = N3.frac (607514549101) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (607514549101 : Int) * 549755813888 = (607514549101 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G031082E2AtanValue.lo = q11EdgeS002G031082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G031082E2.a.hi = N3.frac (303757274551) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (303757274551 : Int) * 274877906944 = (303757274551 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G031082E2AtanValue.hi = q11EdgeS002G031082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G031082E2_exact : edge (q11EdgeS002G031082X - 2) q11EdgeS002G031082Y = q11EdgeS002G031082E2 := by
  rw [q11EdgeS002G031082E2U_exact]
  exact q11EdgeS002G031082E2AtU_exact

end Li2Lean.P0.Q11Data
end
