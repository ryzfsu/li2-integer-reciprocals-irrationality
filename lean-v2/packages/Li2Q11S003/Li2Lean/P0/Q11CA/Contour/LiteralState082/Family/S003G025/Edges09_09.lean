/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G025.Coordinates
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
def q11EdgeS003G025082F00U : Rat := ((14575527018698746318461 : Rat) / 5124434015719686445000)
def q11EdgeS003G025082F00LogArgument : Rat := ((215708709981995202442523421776158801229408521 : Rat) / 26259823981464991623302801929116738025000000)
def q11EdgeS003G025082F00AtanArgument : Rat := ((14575527018698746318461 : Rat) / 1806300669650000000000)
theorem q11EdgeS003G025082F00U_exact : q11EdgeS003G025082X + frequencyEdge 0 = q11EdgeS003G025082F00U := by
  have hBridge1 : q11EdgeS003G025082X = N3.frac (12013310010838903095961) (5124434015719686445000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12013310010838903095961 : Int) * 2 + (1 : Int) * 5124434015719686445000) * (5124434015719686445000 : Int) = (14575527018698746318461 : Int) * 5124434015719686445000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G025082X + frequencyEdge 0) = N3.frac (14575527018698746318461) (5124434015719686445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G025082F00U = N3.frac (14575527018698746318461) (5124434015719686445000) := rfl
  have hInt9 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14575527018698746318461 : Int) * 5124434015719686445000 = (14575527018698746318461 : Int) * 5124434015719686445000 := rfl
  have hBridge12 : (q11EdgeS003G025082X + frequencyEdge 0) = q11EdgeS003G025082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G025082F00LogArgument_exact : q11EdgeS003G025082F00U ^ 2 + q11EdgeS003G025082Y ^ 2 = q11EdgeS003G025082F00LogArgument := by
  have hBridge1 : q11EdgeS003G025082F00U = N3.frac (14575527018698746318461) (5124434015719686445000) := rfl
  have hInt2 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14575527018698746318461 : Int) * (14575527018698746318461 : Int) * (26259823981464991623302801929116738025000000 : Int) = (212445987872817164011400921776158801229408521 : Int) * 5124434015719686445000 * 5124434015719686445000 := rfl
  have hBridge6 : (q11EdgeS003G025082F00U * q11EdgeS003G025082F00U) = N3.frac (212445987872817164011400921776158801229408521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F00U ^ 2) = (q11EdgeS003G025082F00U * q11EdgeS003G025082F00U) := pow_two q11EdgeS003G025082F00U
  have hBridge8 : (q11EdgeS003G025082F00U ^ 2) = N3.frac (212445987872817164011400921776158801229408521) (26259823981464991623302801929116738025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt10 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1050392959258599664932112077164669521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (361260133930000000 : Int) * (361260133930000000 : Int) * (1050392959258599664932112077164669521 : Int) = (130508884367121537244900000000000000 : Int) * 1024886803143937289 * 1024886803143937289 := rfl
  have hBridge14 : (q11EdgeS003G025082Y * q11EdgeS003G025082Y) = N3.frac (130508884367121537244900000000000000) (1050392959258599664932112077164669521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G025082Y ^ 2) = (q11EdgeS003G025082Y * q11EdgeS003G025082Y) := pow_two q11EdgeS003G025082Y
  have hBridge16 : (q11EdgeS003G025082Y ^ 2) = N3.frac (130508884367121537244900000000000000) (1050392959258599664932112077164669521) := hBridge15.trans hBridge14
  have hInt17 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1050392959258599664932112077164669521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((212445987872817164011400921776158801229408521 : Int) * 1050392959258599664932112077164669521 + (130508884367121537244900000000000000 : Int) * 26259823981464991623302801929116738025000000) * (26259823981464991623302801929116738025000000 : Int) = (215708709981995202442523421776158801229408521 : Int) * 26259823981464991623302801929116738025000000 * 1050392959258599664932112077164669521 := rfl
  have hBridge21 : ((q11EdgeS003G025082F00U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = N3.frac (215708709981995202442523421776158801229408521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G025082F00LogArgument = N3.frac (215708709981995202442523421776158801229408521) (26259823981464991623302801929116738025000000) := rfl
  have hInt23 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (215708709981995202442523421776158801229408521 : Int) * 26259823981464991623302801929116738025000000 = (215708709981995202442523421776158801229408521 : Int) * 26259823981464991623302801929116738025000000 := rfl
  have hBridge26 : ((q11EdgeS003G025082F00U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = q11EdgeS003G025082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G025082F00AtanArgument_exact : q11EdgeS003G025082F00U / q11EdgeS003G025082Y = q11EdgeS003G025082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G025082F00U = N3.frac (14575527018698746318461) (5124434015719686445000) := rfl
  have hBridge2 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (361260133930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14575527018698746318461 : Int) * 1024886803143937289 * (1806300669650000000000 : Int) = (14575527018698746318461 : Int) * 5124434015719686445000 * (361260133930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G025082F00U / q11EdgeS003G025082Y) = N3.frac (14575527018698746318461) (1806300669650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G025082F00AtanArgument = N3.frac (14575527018698746318461) (1806300669650000000000) := rfl
  have hInt10 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14575527018698746318461 : Int) * 1806300669650000000000 = (14575527018698746318461 : Int) * 1806300669650000000000 := rfl
  have hBridge13 : (q11EdgeS003G025082F00U / q11EdgeS003G025082Y) = q11EdgeS003G025082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G025082F00LogK : Int := 3
def q11EdgeS003G025082F00LogDown : Rat := ((564489300759 : Rat) / 549755813888)
def q11EdgeS003G025082F00LogUp : Rat := ((1128978601519 : Rat) / 1099511627776)
def q11EdgeS003G025082F00LogY : Rat := ((14733486871 : Rat) / 1114245114647)
theorem q11EdgeS003G025082F00LogK_exact : logRed q11EdgeS003G025082F00LogArgument = q11EdgeS003G025082F00LogK := by
  have hBridge1 : q11EdgeS003G025082F00LogArgument = N3.frac (215708709981995202442523421776158801229408521) (26259823981464991623302801929116738025000000) := rfl
  have hInt2 : (26259823981464991623302801929116738025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4888879631261277877134121350182221753066119 : Int) * 215708709981995202442523421776158801229408521 + (40159215052658921978571794324134136890434823 : Int) * 26259823981464991623302801929116738025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G025082F00LogArgument.num = (215708709981995202442523421776158801229408521 : Int) ∧ q11EdgeS003G025082F00LogArgument.den = (26259823981464991623302801929116738025000000 : Nat) := N3.canonical hInt2 (-4888879631261277877134121350182221753066119) (40159215052658921978571794324134136890434823) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 215708709981995202442523421776158801229408521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (215708709981995202442523421776158801229408521 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 215708709981995202442523421776158801229408521 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26259823981464991623302801929116738025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26259823981464991623302801929116738025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26259823981464991623302801929116738025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (210078591851719932986422415432933904200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215708709981995202442523421776158801229408521 : Int) * 1 * (210078591851719932986422415432933904200000000 : Int) = (215708709981995202442523421776158801229408521 : Int) * 26259823981464991623302801929116738025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G025082F00LogArgument / pow2z (3 : Int)) = N3.frac (215708709981995202442523421776158801229408521) (210078591851719932986422415432933904200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (210078591851719932986422415432933904200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210078591851719932986422415432933904199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (215708709981995202442523421776158801229408521 : Int) * 3 ≤ (4 : Int) * 210078591851719932986422415432933904200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193188237460894124618119396403259213111774437 rfl
  have hBridge42 : (q11EdgeS003G025082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (210078591851719932986422415432933904200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210078591851719932986422415432933904199999999 rfl
  have hInt45 : (2 : Int) * 210078591851719932986422415432933904200000000 ≤ (215708709981995202442523421776158801229408521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226968946242545741354725434462608595288225563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G025082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G025082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G025082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 215708709981995202442523421776158801229408521 : Int) - (Nat.log2 26259823981464991623302801929116738025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G025082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G025082F00LogDown_exact : rdn (q11EdgeS003G025082F00LogArgument / pow2z q11EdgeS003G025082F00LogK) = q11EdgeS003G025082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G025082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G025082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F00LogArgument = N3.frac (215708709981995202442523421776158801229408521) (26259823981464991623302801929116738025000000) := rfl
  have hInt10 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210078591851719932986422415432933904200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (215708709981995202442523421776158801229408521 : Int) * 1 * (210078591851719932986422415432933904200000000 : Int) = (215708709981995202442523421776158801229408521 : Int) * 26259823981464991623302801929116738025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F00LogArgument / pow2z q11EdgeS003G025082F00LogK) = N3.frac (215708709981995202442523421776158801229408521) (210078591851719932986422415432933904200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (210078591851719932986422415432933904200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1128978601518 : Int) * 210078591851719932986422415432933904200000000 ≤ (215708709981995202442523421776158801229408521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139164723785722700628428964972006350794679296 rfl
  have hInt18 : (215708709981995202442523421776158801229408521 : Int) * 1099511627776 < ((1128978601518 : Int)+1) * 210078591851719932986422415432933904200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70913868065997232357993450460927553405320703 rfl
  have hBridge19 : (rdn (q11EdgeS003G025082F00LogArgument / pow2z q11EdgeS003G025082F00LogK)) = N3.frac (1128978601518) 1099511627776 := root129_rdn_cert (1128978601518 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082F00LogDown = N3.frac (564489300759) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1128978601518 : Int) * 549755813888 = (564489300759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G025082F00LogArgument / pow2z q11EdgeS003G025082F00LogK)) = q11EdgeS003G025082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082F00LogUp_exact : rup (q11EdgeS003G025082F00LogArgument / pow2z q11EdgeS003G025082F00LogK) = q11EdgeS003G025082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G025082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G025082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F00LogArgument = N3.frac (215708709981995202442523421776158801229408521) (26259823981464991623302801929116738025000000) := rfl
  have hInt10 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210078591851719932986422415432933904200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (215708709981995202442523421776158801229408521 : Int) * 1 * (210078591851719932986422415432933904200000000 : Int) = (215708709981995202442523421776158801229408521 : Int) * 26259823981464991623302801929116738025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F00LogArgument / pow2z q11EdgeS003G025082F00LogK) = N3.frac (215708709981995202442523421776158801229408521) (210078591851719932986422415432933904200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (210078591851719932986422415432933904200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1128978601519 : Int)-1) * 210078591851719932986422415432933904200000000 < (215708709981995202442523421776158801229408521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139164723785722700628428964972006350794679295 rfl
  have hInt18 : (215708709981995202442523421776158801229408521 : Int) * 1099511627776 ≤ (1128978601519 : Int) * 210078591851719932986422415432933904200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70913868065997232357993450460927553405320704 rfl
  have hBridge19 : (rup (q11EdgeS003G025082F00LogArgument / pow2z q11EdgeS003G025082F00LogK)) = N3.frac (1128978601519) 1099511627776 := root129_rup_cert (1128978601519 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082F00LogUp = N3.frac (1128978601519) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1128978601519 : Int) * 1099511627776 = (1128978601519 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G025082F00LogArgument / pow2z q11EdgeS003G025082F00LogK)) = q11EdgeS003G025082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082F00LogY_exact : logCoordinate q11EdgeS003G025082F00LogDown = q11EdgeS003G025082F00LogY := by
  have hBridge1 : q11EdgeS003G025082F00LogDown = N3.frac (564489300759) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((564489300759 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (14733486871 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G025082F00LogDown - (1 : Rat)) = N3.frac (14733486871) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((564489300759 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1114245114647 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G025082F00LogDown + (1 : Rat)) = N3.frac (1114245114647) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14733486871 : Int) * 549755813888 * (1114245114647 : Int) = (14733486871 : Int) * 549755813888 * (1114245114647 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G025082F00LogDown - (1 : Rat)) / (q11EdgeS003G025082F00LogDown + (1 : Rat))) = N3.frac (14733486871) (1114245114647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G025082F00LogDown = ((q11EdgeS003G025082F00LogDown - (1 : Rat)) / (q11EdgeS003G025082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G025082F00LogDown = N3.frac (14733486871) (1114245114647) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G025082F00LogY = N3.frac (14733486871) (1114245114647) := rfl
  have hInt23 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14733486871 : Int) * 1114245114647 = (14733486871 : Int) * 1114245114647 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G025082F00LogDown = q11EdgeS003G025082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G025082F00LogH0 : Rat := ((1460285921538271830603509787838077064493233025281991741011799143737587512448302228393551847191179053856566108794626588487796 : Rat) / 1460200810380655451203967090663786140895524380900097712485188400347539179771906070303964684194996426329648458651857600964255)
def q11EdgeS003G025082F00LogH1 : Rat := ((392080656441247327519490748044842801631028929745314599194114250345746596441100180326134688521536901 : Rat) / 1176118571868329773802635911706010254468439781290755092921086479110140612393773443139166640584779695)
def q11EdgeS003G025082F00LogH2 : Rat := ((189484577879001166335983990386515539207221650327927630822321053752769876896 : Rat) / 947304566098003287754238170208208840416838206752753057808973308487287121855)
def q11EdgeS003G025082F00LogH3 : Rat := ((21803146501732944795383490792872012435711901645305 : Rat) / 152601270384597157590422469698799843342464590305219)
def q11EdgeS003G025082F00LogH4 : Rat := ((13658917611380169277616468 : Rat) / 122912675375955911219526291)
def q11EdgeS003G025082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082F00LogP1 : Rat := ((217075635377929370641 : Rat) / 1241542175514706173934609)
def q11EdgeS003G025082F00LogP2 : Rat := ((47121831474731741376921473263102352750881 : Rat) / 1541426973581789470610327976755553973156207982881)
def q11EdgeS003G025082F00LogP3 : Rat := ((10229001507549103326747635066609376445794270666741831388284721 : Rat) / 1913746598177784419705531656986280485690582235864147591533279411085428529)
def q11EdgeS003G025082F00LogP4 : Rat := ((2220467001533019000368228197514110791083658138293334594120185158475018908046276161 : Rat) / 2375997114885514694550779619608101524178666224829808268527447432545738610896512006341750789060161)
def q11EdgeS003G025082F00LogP5 : Rat := ((482009285193505769390480622790140451373615160483936977871304144594615117158004750272941435430411589201 : Rat) / 2949900627031627174149428465987446749283887638182015580778158384540483191458396101624171079181810962282118098286581012049)
def q11EdgeS003G025082F00LogP6 : Rat := ((104632471841441828562902059473512034168697635415303568326024810502817413398211029803664401239809223701232808493326562047841 : Rat) / 3662426042037042260809338040567627057272880122297374585755341811879231541104386814685368195490319105156398667102295077363668750262730871567103841)
theorem q11EdgeS003G025082F00LogH6_exact : hsum (q11EdgeS003G025082F00LogY ^ 2) 6 0 = q11EdgeS003G025082F00LogH6 := by
  have hBridge1 : q11EdgeS003G025082F00LogY = N3.frac (14733486871) (1114245114647) := rfl
  have hInt2 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14733486871 : Int) * (14733486871 : Int) * (1241542175514706173934609 : Int) = (217075635377929370641 : Int) * 1114245114647 * 1114245114647 := rfl
  have hBridge6 : (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) = N3.frac (217075635377929370641) (1241542175514706173934609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F00LogY ^ 2) = (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) := pow_two q11EdgeS003G025082F00LogY
  have hBridge8 : (q11EdgeS003G025082F00LogY ^ 2) = N3.frac (217075635377929370641) (1241542175514706173934609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G025082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G025082F00LogH5_exact : hsum (q11EdgeS003G025082F00LogY ^ 2) 5 1 = q11EdgeS003G025082F00LogH5 := by
  have hBridge1 : q11EdgeS003G025082F00LogY = N3.frac (14733486871) (1114245114647) := rfl
  have hInt2 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14733486871 : Int) * (14733486871 : Int) * (1241542175514706173934609 : Int) = (217075635377929370641 : Int) * 1114245114647 * 1114245114647 := rfl
  have hBridge6 : (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) = N3.frac (217075635377929370641) (1241542175514706173934609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F00LogY ^ 2) = (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) := pow_two q11EdgeS003G025082F00LogY
  have hBridge8 : (q11EdgeS003G025082F00LogY ^ 2) = N3.frac (217075635377929370641) (1241542175514706173934609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (217075635377929370641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1241542175514706173934609 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G025082F00LogY ^ 2) * q11EdgeS003G025082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082F00LogY ^ 2) * q11EdgeS003G025082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082F00LogY ^ 2) * q11EdgeS003G025082F00LogH6)) = q11EdgeS003G025082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F00LogY ^ 2) 5 0 q11EdgeS003G025082F00LogH6 q11EdgeS003G025082F00LogH5 q11EdgeS003G025082F00LogH6_exact hBridge32
theorem q11EdgeS003G025082F00LogH4_exact : hsum (q11EdgeS003G025082F00LogY ^ 2) 4 2 = q11EdgeS003G025082F00LogH4 := by
  have hBridge1 : q11EdgeS003G025082F00LogY = N3.frac (14733486871) (1114245114647) := rfl
  have hInt2 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14733486871 : Int) * (14733486871 : Int) * (1241542175514706173934609 : Int) = (217075635377929370641 : Int) * 1114245114647 * 1114245114647 := rfl
  have hBridge6 : (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) = N3.frac (217075635377929370641) (1241542175514706173934609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F00LogY ^ 2) = (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) := pow_two q11EdgeS003G025082F00LogY
  have hBridge8 : (q11EdgeS003G025082F00LogY ^ 2) = N3.frac (217075635377929370641) (1241542175514706173934609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F00LogH4 = N3.frac (13658917611380169277616468) (122912675375955911219526291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13656963930661767913280699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (217075635377929370641 : Int) * (1 : Int) * (13656963930661767913280699 : Int) = (217075635377929370641 : Int) * 1241542175514706173934609 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G025082F00LogY ^ 2) * q11EdgeS003G025082F00LogH5) = N3.frac (217075635377929370641) (13656963930661767913280699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13656963930661767913280699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122912675375955911219526291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13656963930661767913280699 + (217075635377929370641 : Int) * 9) * (122912675375955911219526291 : Int) = (13658917611380169277616468 : Int) * 9 * 13656963930661767913280699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082F00LogY ^ 2) * q11EdgeS003G025082F00LogH5)) = N3.frac (13658917611380169277616468) (122912675375955911219526291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122912675375955911219526291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122912675375955911219526291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13658917611380169277616468 : Int) * 122912675375955911219526291 = (13658917611380169277616468 : Int) * 122912675375955911219526291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082F00LogY ^ 2) * q11EdgeS003G025082F00LogH5)) = q11EdgeS003G025082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F00LogY ^ 2) 4 1 q11EdgeS003G025082F00LogH5 q11EdgeS003G025082F00LogH4 q11EdgeS003G025082F00LogH5_exact hBridge32
theorem q11EdgeS003G025082F00LogH3_exact : hsum (q11EdgeS003G025082F00LogY ^ 2) 3 3 = q11EdgeS003G025082F00LogH3 := by
  have hBridge1 : q11EdgeS003G025082F00LogY = N3.frac (14733486871) (1114245114647) := rfl
  have hInt2 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14733486871 : Int) * (14733486871 : Int) * (1241542175514706173934609 : Int) = (217075635377929370641 : Int) * 1114245114647 * 1114245114647 := rfl
  have hBridge6 : (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) = N3.frac (217075635377929370641) (1241542175514706173934609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F00LogY ^ 2) = (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) := pow_two q11EdgeS003G025082F00LogY
  have hBridge8 : (q11EdgeS003G025082F00LogY ^ 2) = N3.frac (217075635377929370641) (1241542175514706173934609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F00LogH3 = N3.frac (21803146501732944795383490792872012435711901645305) (152601270384597157590422469698799843342464590305219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F00LogH4 = N3.frac (13658917611380169277616468) (122912675375955911219526291) := rfl
  have hInt19 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122912675375955911219526291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (152601270384597157590422469698799843342464590305219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (217075635377929370641 : Int) * (13658917611380169277616468 : Int) * (152601270384597157590422469698799843342464590305219 : Int) = (2965018219065139608852264472034815359817315988 : Int) * 1241542175514706173934609 * 122912675375955911219526291 := rfl
  have hBridge23 : ((q11EdgeS003G025082F00LogY ^ 2) * q11EdgeS003G025082F00LogH4) = N3.frac (2965018219065139608852264472034815359817315988) (152601270384597157590422469698799843342464590305219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152601270384597157590422469698799843342464590305219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (152601270384597157590422469698799843342464590305219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 152601270384597157590422469698799843342464590305219 + (2965018219065139608852264472034815359817315988 : Int) * 7) * (152601270384597157590422469698799843342464590305219 : Int) = (21803146501732944795383490792872012435711901645305 : Int) * 7 * 152601270384597157590422469698799843342464590305219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082F00LogY ^ 2) * q11EdgeS003G025082F00LogH4)) = N3.frac (21803146501732944795383490792872012435711901645305) (152601270384597157590422469698799843342464590305219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (152601270384597157590422469698799843342464590305219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (152601270384597157590422469698799843342464590305219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21803146501732944795383490792872012435711901645305 : Int) * 152601270384597157590422469698799843342464590305219 = (21803146501732944795383490792872012435711901645305 : Int) * 152601270384597157590422469698799843342464590305219 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082F00LogY ^ 2) * q11EdgeS003G025082F00LogH4)) = q11EdgeS003G025082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F00LogY ^ 2) 3 2 q11EdgeS003G025082F00LogH4 q11EdgeS003G025082F00LogH3 q11EdgeS003G025082F00LogH4_exact hBridge32
theorem q11EdgeS003G025082F00LogH2_exact : hsum (q11EdgeS003G025082F00LogY ^ 2) 2 4 = q11EdgeS003G025082F00LogH2 := by
  have hBridge1 : q11EdgeS003G025082F00LogY = N3.frac (14733486871) (1114245114647) := rfl
  have hInt2 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14733486871 : Int) * (14733486871 : Int) * (1241542175514706173934609 : Int) = (217075635377929370641 : Int) * 1114245114647 * 1114245114647 := rfl
  have hBridge6 : (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) = N3.frac (217075635377929370641) (1241542175514706173934609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F00LogY ^ 2) = (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) := pow_two q11EdgeS003G025082F00LogY
  have hBridge8 : (q11EdgeS003G025082F00LogY ^ 2) = N3.frac (217075635377929370641) (1241542175514706173934609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F00LogH2 = N3.frac (189484577879001166335983990386515539207221650327927630822321053752769876896) (947304566098003287754238170208208840416838206752753057808973308487287121855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F00LogH3 = N3.frac (21803146501732944795383490792872012435711901645305) (152601270384597157590422469698799843342464590305219) := rfl
  have hInt19 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (152601270384597157590422469698799843342464590305219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (189460913219600657550847634041641768083367641350550611561794661697457424371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (217075635377929370641 : Int) * (21803146501732944795383490792872012435711901645305 : Int) * (189460913219600657550847634041641768083367641350550611561794661697457424371 : Int) = (4732931880101757027271268974754224770801795475403852105278411062490505 : Int) * 1241542175514706173934609 * 152601270384597157590422469698799843342464590305219 := rfl
  have hBridge23 : ((q11EdgeS003G025082F00LogY ^ 2) * q11EdgeS003G025082F00LogH3) = N3.frac (4732931880101757027271268974754224770801795475403852105278411062490505) (189460913219600657550847634041641768083367641350550611561794661697457424371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189460913219600657550847634041641768083367641350550611561794661697457424371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (947304566098003287754238170208208840416838206752753057808973308487287121855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 189460913219600657550847634041641768083367641350550611561794661697457424371 + (4732931880101757027271268974754224770801795475403852105278411062490505 : Int) * 5) * (947304566098003287754238170208208840416838206752753057808973308487287121855 : Int) = (189484577879001166335983990386515539207221650327927630822321053752769876896 : Int) * 5 * 189460913219600657550847634041641768083367641350550611561794661697457424371 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082F00LogY ^ 2) * q11EdgeS003G025082F00LogH3)) = N3.frac (189484577879001166335983990386515539207221650327927630822321053752769876896) (947304566098003287754238170208208840416838206752753057808973308487287121855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (947304566098003287754238170208208840416838206752753057808973308487287121855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (947304566098003287754238170208208840416838206752753057808973308487287121855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (189484577879001166335983990386515539207221650327927630822321053752769876896 : Int) * 947304566098003287754238170208208840416838206752753057808973308487287121855 = (189484577879001166335983990386515539207221650327927630822321053752769876896 : Int) * 947304566098003287754238170208208840416838206752753057808973308487287121855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082F00LogY ^ 2) * q11EdgeS003G025082F00LogH3)) = q11EdgeS003G025082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F00LogY ^ 2) 2 3 q11EdgeS003G025082F00LogH3 q11EdgeS003G025082F00LogH2 q11EdgeS003G025082F00LogH3_exact hBridge32
theorem q11EdgeS003G025082F00LogH1_exact : hsum (q11EdgeS003G025082F00LogY ^ 2) 1 5 = q11EdgeS003G025082F00LogH1 := by
  have hBridge1 : q11EdgeS003G025082F00LogY = N3.frac (14733486871) (1114245114647) := rfl
  have hInt2 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14733486871 : Int) * (14733486871 : Int) * (1241542175514706173934609 : Int) = (217075635377929370641 : Int) * 1114245114647 * 1114245114647 := rfl
  have hBridge6 : (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) = N3.frac (217075635377929370641) (1241542175514706173934609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F00LogY ^ 2) = (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) := pow_two q11EdgeS003G025082F00LogY
  have hBridge8 : (q11EdgeS003G025082F00LogY ^ 2) = N3.frac (217075635377929370641) (1241542175514706173934609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F00LogH1 = N3.frac (392080656441247327519490748044842801631028929745314599194114250345746596441100180326134688521536901) (1176118571868329773802635911706010254468439781290755092921086479110140612393773443139166640584779695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F00LogH2 = N3.frac (189484577879001166335983990386515539207221650327927630822321053752769876896) (947304566098003287754238170208208840416838206752753057808973308487287121855) := rfl
  have hInt19 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (947304566098003287754238170208208840416838206752753057808973308487287121855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1176118571868329773802635911706010254468439781290755092921086479110140612393773443139166640584779695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (217075635377929370641 : Int) * (189484577879001166335983990386515539207221650327927630822321053752769876896 : Int) * (1176118571868329773802635911706010254468439781290755092921086479110140612393773443139166640584779695 : Int) = (41132485137402918612110809506050141549002648396234887085423975699725643175699279745808326610336 : Int) * 1241542175514706173934609 * 947304566098003287754238170208208840416838206752753057808973308487287121855 := rfl
  have hBridge23 : ((q11EdgeS003G025082F00LogY ^ 2) * q11EdgeS003G025082F00LogH2) = N3.frac (41132485137402918612110809506050141549002648396234887085423975699725643175699279745808326610336) (1176118571868329773802635911706010254468439781290755092921086479110140612393773443139166640584779695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1176118571868329773802635911706010254468439781290755092921086479110140612393773443139166640584779695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1176118571868329773802635911706010254468439781290755092921086479110140612393773443139166640584779695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1176118571868329773802635911706010254468439781290755092921086479110140612393773443139166640584779695 + (41132485137402918612110809506050141549002648396234887085423975699725643175699279745808326610336 : Int) * 3) * (1176118571868329773802635911706010254468439781290755092921086479110140612393773443139166640584779695 : Int) = (392080656441247327519490748044842801631028929745314599194114250345746596441100180326134688521536901 : Int) * 3 * 1176118571868329773802635911706010254468439781290755092921086479110140612393773443139166640584779695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082F00LogY ^ 2) * q11EdgeS003G025082F00LogH2)) = N3.frac (392080656441247327519490748044842801631028929745314599194114250345746596441100180326134688521536901) (1176118571868329773802635911706010254468439781290755092921086479110140612393773443139166640584779695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1176118571868329773802635911706010254468439781290755092921086479110140612393773443139166640584779695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1176118571868329773802635911706010254468439781290755092921086479110140612393773443139166640584779695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (392080656441247327519490748044842801631028929745314599194114250345746596441100180326134688521536901 : Int) * 1176118571868329773802635911706010254468439781290755092921086479110140612393773443139166640584779695 = (392080656441247327519490748044842801631028929745314599194114250345746596441100180326134688521536901 : Int) * 1176118571868329773802635911706010254468439781290755092921086479110140612393773443139166640584779695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082F00LogY ^ 2) * q11EdgeS003G025082F00LogH2)) = q11EdgeS003G025082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F00LogY ^ 2) 1 4 q11EdgeS003G025082F00LogH2 q11EdgeS003G025082F00LogH1 q11EdgeS003G025082F00LogH2_exact hBridge32
theorem q11EdgeS003G025082F00LogH0_exact : hsum (q11EdgeS003G025082F00LogY ^ 2) 0 6 = q11EdgeS003G025082F00LogH0 := by
  have hBridge1 : q11EdgeS003G025082F00LogY = N3.frac (14733486871) (1114245114647) := rfl
  have hInt2 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14733486871 : Int) * (14733486871 : Int) * (1241542175514706173934609 : Int) = (217075635377929370641 : Int) * 1114245114647 * 1114245114647 := rfl
  have hBridge6 : (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) = N3.frac (217075635377929370641) (1241542175514706173934609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F00LogY ^ 2) = (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) := pow_two q11EdgeS003G025082F00LogY
  have hBridge8 : (q11EdgeS003G025082F00LogY ^ 2) = N3.frac (217075635377929370641) (1241542175514706173934609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F00LogH0 = N3.frac (1460285921538271830603509787838077064493233025281991741011799143737587512448302228393551847191179053856566108794626588487796) (1460200810380655451203967090663786140895524380900097712485188400347539179771906070303964684194996426329648458651857600964255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F00LogH1 = N3.frac (392080656441247327519490748044842801631028929745314599194114250345746596441100180326134688521536901) (1176118571868329773802635911706010254468439781290755092921086479110140612393773443139166640584779695) := rfl
  have hInt19 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1176118571868329773802635911706010254468439781290755092921086479110140612393773443139166640584779695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1460200810380655451203967090663786140895524380900097712485188400347539179771906070303964684194996426329648458651857600964255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (217075635377929370641 : Int) * (392080656441247327519490748044842801631028929745314599194114250345746596441100180326134688521536901 : Int) * (1460200810380655451203967090663786140895524380900097712485188400347539179771906070303964684194996426329648458651857600964255 : Int) = (85111157616379399542697174290923597708644381894028526610743390048332676396158089587162996182627526917650142768987523541 : Int) * 1241542175514706173934609 * 1176118571868329773802635911706010254468439781290755092921086479110140612393773443139166640584779695 := rfl
  have hBridge23 : ((q11EdgeS003G025082F00LogY ^ 2) * q11EdgeS003G025082F00LogH1) = N3.frac (85111157616379399542697174290923597708644381894028526610743390048332676396158089587162996182627526917650142768987523541) (1460200810380655451203967090663786140895524380900097712485188400347539179771906070303964684194996426329648458651857600964255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1460200810380655451203967090663786140895524380900097712485188400347539179771906070303964684194996426329648458651857600964255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1460200810380655451203967090663786140895524380900097712485188400347539179771906070303964684194996426329648458651857600964255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1460200810380655451203967090663786140895524380900097712485188400347539179771906070303964684194996426329648458651857600964255 + (85111157616379399542697174290923597708644381894028526610743390048332676396158089587162996182627526917650142768987523541 : Int) * 1) * (1460200810380655451203967090663786140895524380900097712485188400347539179771906070303964684194996426329648458651857600964255 : Int) = (1460285921538271830603509787838077064493233025281991741011799143737587512448302228393551847191179053856566108794626588487796 : Int) * 1 * 1460200810380655451203967090663786140895524380900097712485188400347539179771906070303964684194996426329648458651857600964255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082F00LogY ^ 2) * q11EdgeS003G025082F00LogH1)) = N3.frac (1460285921538271830603509787838077064493233025281991741011799143737587512448302228393551847191179053856566108794626588487796) (1460200810380655451203967090663786140895524380900097712485188400347539179771906070303964684194996426329648458651857600964255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1460200810380655451203967090663786140895524380900097712485188400347539179771906070303964684194996426329648458651857600964255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1460200810380655451203967090663786140895524380900097712485188400347539179771906070303964684194996426329648458651857600964255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1460285921538271830603509787838077064493233025281991741011799143737587512448302228393551847191179053856566108794626588487796 : Int) * 1460200810380655451203967090663786140895524380900097712485188400347539179771906070303964684194996426329648458651857600964255 = (1460285921538271830603509787838077064493233025281991741011799143737587512448302228393551847191179053856566108794626588487796 : Int) * 1460200810380655451203967090663786140895524380900097712485188400347539179771906070303964684194996426329648458651857600964255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082F00LogY ^ 2) * q11EdgeS003G025082F00LogH1)) = q11EdgeS003G025082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F00LogY ^ 2) 0 5 q11EdgeS003G025082F00LogH1 q11EdgeS003G025082F00LogH0 q11EdgeS003G025082F00LogH1_exact hBridge32
theorem q11EdgeS003G025082F00LogP0_exact : (q11EdgeS003G025082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G025082F00LogP0 := by
  have hBridge1 : q11EdgeS003G025082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G025082F00LogP1_exact : (q11EdgeS003G025082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G025082F00LogP1 := by
  have hBridge1 : q11EdgeS003G025082F00LogP1 = N3.frac (217075635377929370641) (1241542175514706173934609) := rfl
  have hBridge2 : q11EdgeS003G025082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082F00LogY = N3.frac (14733486871) (1114245114647) := rfl
  have hInt4 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14733486871 : Int) * (14733486871 : Int) * (1241542175514706173934609 : Int) = (217075635377929370641 : Int) * 1114245114647 * 1114245114647 := rfl
  have hBridge8 : (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) = N3.frac (217075635377929370641) (1241542175514706173934609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F00LogY ^ 2) = (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) := pow_two q11EdgeS003G025082F00LogY
  have hBridge10 : (q11EdgeS003G025082F00LogY ^ 2) = N3.frac (217075635377929370641) (1241542175514706173934609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (217075635377929370641 : Int) * (1241542175514706173934609 : Int) = (217075635377929370641 : Int) * 1 * 1241542175514706173934609 := rfl
  have hBridge15 : (q11EdgeS003G025082F00LogP0 * (q11EdgeS003G025082F00LogY ^ 2)) = N3.frac (217075635377929370641) (1241542175514706173934609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (217075635377929370641 : Int) * 1241542175514706173934609 = (217075635377929370641 : Int) * 1241542175514706173934609 := rfl
  have hBridge19 : (q11EdgeS003G025082F00LogP0 * (q11EdgeS003G025082F00LogY ^ 2)) = q11EdgeS003G025082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F00LogY ^ 2) 0 q11EdgeS003G025082F00LogP0 q11EdgeS003G025082F00LogP1 q11EdgeS003G025082F00LogP0_exact hBridge19
theorem q11EdgeS003G025082F00LogP2_exact : (q11EdgeS003G025082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G025082F00LogP2 := by
  have hBridge1 : q11EdgeS003G025082F00LogP2 = N3.frac (47121831474731741376921473263102352750881) (1541426973581789470610327976755553973156207982881) := rfl
  have hBridge2 : q11EdgeS003G025082F00LogP1 = N3.frac (217075635377929370641) (1241542175514706173934609) := rfl
  have hBridge3 : q11EdgeS003G025082F00LogY = N3.frac (14733486871) (1114245114647) := rfl
  have hInt4 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14733486871 : Int) * (14733486871 : Int) * (1241542175514706173934609 : Int) = (217075635377929370641 : Int) * 1114245114647 * 1114245114647 := rfl
  have hBridge8 : (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) = N3.frac (217075635377929370641) (1241542175514706173934609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F00LogY ^ 2) = (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) := pow_two q11EdgeS003G025082F00LogY
  have hBridge10 : (q11EdgeS003G025082F00LogY ^ 2) = N3.frac (217075635377929370641) (1241542175514706173934609) := hBridge9.trans hBridge8
  have hInt11 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1541426973581789470610327976755553973156207982881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (217075635377929370641 : Int) * (217075635377929370641 : Int) * (1541426973581789470610327976755553973156207982881 : Int) = (47121831474731741376921473263102352750881 : Int) * 1241542175514706173934609 * 1241542175514706173934609 := rfl
  have hBridge15 : (q11EdgeS003G025082F00LogP1 * (q11EdgeS003G025082F00LogY ^ 2)) = N3.frac (47121831474731741376921473263102352750881) (1541426973581789470610327976755553973156207982881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1541426973581789470610327976755553973156207982881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1541426973581789470610327976755553973156207982881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47121831474731741376921473263102352750881 : Int) * 1541426973581789470610327976755553973156207982881 = (47121831474731741376921473263102352750881 : Int) * 1541426973581789470610327976755553973156207982881 := rfl
  have hBridge19 : (q11EdgeS003G025082F00LogP1 * (q11EdgeS003G025082F00LogY ^ 2)) = q11EdgeS003G025082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F00LogY ^ 2) 1 q11EdgeS003G025082F00LogP1 q11EdgeS003G025082F00LogP2 q11EdgeS003G025082F00LogP1_exact hBridge19
theorem q11EdgeS003G025082F00LogP3_exact : (q11EdgeS003G025082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G025082F00LogP3 := by
  have hBridge1 : q11EdgeS003G025082F00LogP3 = N3.frac (10229001507549103326747635066609376445794270666741831388284721) (1913746598177784419705531656986280485690582235864147591533279411085428529) := rfl
  have hBridge2 : q11EdgeS003G025082F00LogP2 = N3.frac (47121831474731741376921473263102352750881) (1541426973581789470610327976755553973156207982881) := rfl
  have hBridge3 : q11EdgeS003G025082F00LogY = N3.frac (14733486871) (1114245114647) := rfl
  have hInt4 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14733486871 : Int) * (14733486871 : Int) * (1241542175514706173934609 : Int) = (217075635377929370641 : Int) * 1114245114647 * 1114245114647 := rfl
  have hBridge8 : (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) = N3.frac (217075635377929370641) (1241542175514706173934609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F00LogY ^ 2) = (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) := pow_two q11EdgeS003G025082F00LogY
  have hBridge10 : (q11EdgeS003G025082F00LogY ^ 2) = N3.frac (217075635377929370641) (1241542175514706173934609) := hBridge9.trans hBridge8
  have hInt11 : (1541426973581789470610327976755553973156207982881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1913746598177784419705531656986280485690582235864147591533279411085428529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47121831474731741376921473263102352750881 : Int) * (217075635377929370641 : Int) * (1913746598177784419705531656986280485690582235864147591533279411085428529 : Int) = (10229001507549103326747635066609376445794270666741831388284721 : Int) * 1541426973581789470610327976755553973156207982881 * 1241542175514706173934609 := rfl
  have hBridge15 : (q11EdgeS003G025082F00LogP2 * (q11EdgeS003G025082F00LogY ^ 2)) = N3.frac (10229001507549103326747635066609376445794270666741831388284721) (1913746598177784419705531656986280485690582235864147591533279411085428529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1913746598177784419705531656986280485690582235864147591533279411085428529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1913746598177784419705531656986280485690582235864147591533279411085428529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10229001507549103326747635066609376445794270666741831388284721 : Int) * 1913746598177784419705531656986280485690582235864147591533279411085428529 = (10229001507549103326747635066609376445794270666741831388284721 : Int) * 1913746598177784419705531656986280485690582235864147591533279411085428529 := rfl
  have hBridge19 : (q11EdgeS003G025082F00LogP2 * (q11EdgeS003G025082F00LogY ^ 2)) = q11EdgeS003G025082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F00LogY ^ 2) 2 q11EdgeS003G025082F00LogP2 q11EdgeS003G025082F00LogP3 q11EdgeS003G025082F00LogP2_exact hBridge19
theorem q11EdgeS003G025082F00LogP4_exact : (q11EdgeS003G025082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G025082F00LogP4 := by
  have hBridge1 : q11EdgeS003G025082F00LogP4 = N3.frac (2220467001533019000368228197514110791083658138293334594120185158475018908046276161) (2375997114885514694550779619608101524178666224829808268527447432545738610896512006341750789060161) := rfl
  have hBridge2 : q11EdgeS003G025082F00LogP3 = N3.frac (10229001507549103326747635066609376445794270666741831388284721) (1913746598177784419705531656986280485690582235864147591533279411085428529) := rfl
  have hBridge3 : q11EdgeS003G025082F00LogY = N3.frac (14733486871) (1114245114647) := rfl
  have hInt4 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14733486871 : Int) * (14733486871 : Int) * (1241542175514706173934609 : Int) = (217075635377929370641 : Int) * 1114245114647 * 1114245114647 := rfl
  have hBridge8 : (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) = N3.frac (217075635377929370641) (1241542175514706173934609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F00LogY ^ 2) = (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) := pow_two q11EdgeS003G025082F00LogY
  have hBridge10 : (q11EdgeS003G025082F00LogY ^ 2) = N3.frac (217075635377929370641) (1241542175514706173934609) := hBridge9.trans hBridge8
  have hInt11 : (1913746598177784419705531656986280485690582235864147591533279411085428529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2375997114885514694550779619608101524178666224829808268527447432545738610896512006341750789060161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10229001507549103326747635066609376445794270666741831388284721 : Int) * (217075635377929370641 : Int) * (2375997114885514694550779619608101524178666224829808268527447432545738610896512006341750789060161 : Int) = (2220467001533019000368228197514110791083658138293334594120185158475018908046276161 : Int) * 1913746598177784419705531656986280485690582235864147591533279411085428529 * 1241542175514706173934609 := rfl
  have hBridge15 : (q11EdgeS003G025082F00LogP3 * (q11EdgeS003G025082F00LogY ^ 2)) = N3.frac (2220467001533019000368228197514110791083658138293334594120185158475018908046276161) (2375997114885514694550779619608101524178666224829808268527447432545738610896512006341750789060161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2375997114885514694550779619608101524178666224829808268527447432545738610896512006341750789060161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2375997114885514694550779619608101524178666224829808268527447432545738610896512006341750789060161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2220467001533019000368228197514110791083658138293334594120185158475018908046276161 : Int) * 2375997114885514694550779619608101524178666224829808268527447432545738610896512006341750789060161 = (2220467001533019000368228197514110791083658138293334594120185158475018908046276161 : Int) * 2375997114885514694550779619608101524178666224829808268527447432545738610896512006341750789060161 := rfl
  have hBridge19 : (q11EdgeS003G025082F00LogP3 * (q11EdgeS003G025082F00LogY ^ 2)) = q11EdgeS003G025082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F00LogY ^ 2) 3 q11EdgeS003G025082F00LogP3 q11EdgeS003G025082F00LogP4 q11EdgeS003G025082F00LogP3_exact hBridge19
theorem q11EdgeS003G025082F00LogP5_exact : (q11EdgeS003G025082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G025082F00LogP5 := by
  have hBridge1 : q11EdgeS003G025082F00LogP5 = N3.frac (482009285193505769390480622790140451373615160483936977871304144594615117158004750272941435430411589201) (2949900627031627174149428465987446749283887638182015580778158384540483191458396101624171079181810962282118098286581012049) := rfl
  have hBridge2 : q11EdgeS003G025082F00LogP4 = N3.frac (2220467001533019000368228197514110791083658138293334594120185158475018908046276161) (2375997114885514694550779619608101524178666224829808268527447432545738610896512006341750789060161) := rfl
  have hBridge3 : q11EdgeS003G025082F00LogY = N3.frac (14733486871) (1114245114647) := rfl
  have hInt4 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14733486871 : Int) * (14733486871 : Int) * (1241542175514706173934609 : Int) = (217075635377929370641 : Int) * 1114245114647 * 1114245114647 := rfl
  have hBridge8 : (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) = N3.frac (217075635377929370641) (1241542175514706173934609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F00LogY ^ 2) = (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) := pow_two q11EdgeS003G025082F00LogY
  have hBridge10 : (q11EdgeS003G025082F00LogY ^ 2) = N3.frac (217075635377929370641) (1241542175514706173934609) := hBridge9.trans hBridge8
  have hInt11 : (2375997114885514694550779619608101524178666224829808268527447432545738610896512006341750789060161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2949900627031627174149428465987446749283887638182015580778158384540483191458396101624171079181810962282118098286581012049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2220467001533019000368228197514110791083658138293334594120185158475018908046276161 : Int) * (217075635377929370641 : Int) * (2949900627031627174149428465987446749283887638182015580778158384540483191458396101624171079181810962282118098286581012049 : Int) = (482009285193505769390480622790140451373615160483936977871304144594615117158004750272941435430411589201 : Int) * 2375997114885514694550779619608101524178666224829808268527447432545738610896512006341750789060161 * 1241542175514706173934609 := rfl
  have hBridge15 : (q11EdgeS003G025082F00LogP4 * (q11EdgeS003G025082F00LogY ^ 2)) = N3.frac (482009285193505769390480622790140451373615160483936977871304144594615117158004750272941435430411589201) (2949900627031627174149428465987446749283887638182015580778158384540483191458396101624171079181810962282118098286581012049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2949900627031627174149428465987446749283887638182015580778158384540483191458396101624171079181810962282118098286581012049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2949900627031627174149428465987446749283887638182015580778158384540483191458396101624171079181810962282118098286581012049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (482009285193505769390480622790140451373615160483936977871304144594615117158004750272941435430411589201 : Int) * 2949900627031627174149428465987446749283887638182015580778158384540483191458396101624171079181810962282118098286581012049 = (482009285193505769390480622790140451373615160483936977871304144594615117158004750272941435430411589201 : Int) * 2949900627031627174149428465987446749283887638182015580778158384540483191458396101624171079181810962282118098286581012049 := rfl
  have hBridge19 : (q11EdgeS003G025082F00LogP4 * (q11EdgeS003G025082F00LogY ^ 2)) = q11EdgeS003G025082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F00LogY ^ 2) 4 q11EdgeS003G025082F00LogP4 q11EdgeS003G025082F00LogP5 q11EdgeS003G025082F00LogP4_exact hBridge19
theorem q11EdgeS003G025082F00LogP6_exact : (q11EdgeS003G025082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G025082F00LogP6 := by
  have hBridge1 : q11EdgeS003G025082F00LogP6 = N3.frac (104632471841441828562902059473512034168697635415303568326024810502817413398211029803664401239809223701232808493326562047841) (3662426042037042260809338040567627057272880122297374585755341811879231541104386814685368195490319105156398667102295077363668750262730871567103841) := rfl
  have hBridge2 : q11EdgeS003G025082F00LogP5 = N3.frac (482009285193505769390480622790140451373615160483936977871304144594615117158004750272941435430411589201) (2949900627031627174149428465987446749283887638182015580778158384540483191458396101624171079181810962282118098286581012049) := rfl
  have hBridge3 : q11EdgeS003G025082F00LogY = N3.frac (14733486871) (1114245114647) := rfl
  have hInt4 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14733486871 : Int) * (14733486871 : Int) * (1241542175514706173934609 : Int) = (217075635377929370641 : Int) * 1114245114647 * 1114245114647 := rfl
  have hBridge8 : (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) = N3.frac (217075635377929370641) (1241542175514706173934609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F00LogY ^ 2) = (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) := pow_two q11EdgeS003G025082F00LogY
  have hBridge10 : (q11EdgeS003G025082F00LogY ^ 2) = N3.frac (217075635377929370641) (1241542175514706173934609) := hBridge9.trans hBridge8
  have hInt11 : (2949900627031627174149428465987446749283887638182015580778158384540483191458396101624171079181810962282118098286581012049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3662426042037042260809338040567627057272880122297374585755341811879231541104386814685368195490319105156398667102295077363668750262730871567103841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (482009285193505769390480622790140451373615160483936977871304144594615117158004750272941435430411589201 : Int) * (217075635377929370641 : Int) * (3662426042037042260809338040567627057272880122297374585755341811879231541104386814685368195490319105156398667102295077363668750262730871567103841 : Int) = (104632471841441828562902059473512034168697635415303568326024810502817413398211029803664401239809223701232808493326562047841 : Int) * 2949900627031627174149428465987446749283887638182015580778158384540483191458396101624171079181810962282118098286581012049 * 1241542175514706173934609 := rfl
  have hBridge15 : (q11EdgeS003G025082F00LogP5 * (q11EdgeS003G025082F00LogY ^ 2)) = N3.frac (104632471841441828562902059473512034168697635415303568326024810502817413398211029803664401239809223701232808493326562047841) (3662426042037042260809338040567627057272880122297374585755341811879231541104386814685368195490319105156398667102295077363668750262730871567103841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3662426042037042260809338040567627057272880122297374585755341811879231541104386814685368195490319105156398667102295077363668750262730871567103841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3662426042037042260809338040567627057272880122297374585755341811879231541104386814685368195490319105156398667102295077363668750262730871567103841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104632471841441828562902059473512034168697635415303568326024810502817413398211029803664401239809223701232808493326562047841 : Int) * 3662426042037042260809338040567627057272880122297374585755341811879231541104386814685368195490319105156398667102295077363668750262730871567103841 = (104632471841441828562902059473512034168697635415303568326024810502817413398211029803664401239809223701232808493326562047841 : Int) * 3662426042037042260809338040567627057272880122297374585755341811879231541104386814685368195490319105156398667102295077363668750262730871567103841 := rfl
  have hBridge19 : (q11EdgeS003G025082F00LogP5 * (q11EdgeS003G025082F00LogY ^ 2)) = q11EdgeS003G025082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F00LogY ^ 2) 5 q11EdgeS003G025082F00LogP5 q11EdgeS003G025082F00LogP6 q11EdgeS003G025082F00LogP5_exact hBridge19
def q11EdgeS003G025082F00LogPositive : QI := ⟨((1157724592903 : Rat) / 549755813888), ((144715574113 : Rat) / 68719476736)⟩
theorem q11EdgeS003G025082F00LogPositive_exact : logPos q11EdgeS003G025082F00LogArgument q11EdgeS003G025082F00LogK = q11EdgeS003G025082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G025082F00LogArgument q11EdgeS003G025082F00LogK q11EdgeS003G025082F00LogDown q11EdgeS003G025082F00LogUp q11EdgeS003G025082F00LogY q11EdgeS003G025082F00LogH0 q11EdgeS003G025082F00LogP6 q11EdgeS003G025082F00LogPositive
    q11EdgeS003G025082F00LogDown_exact q11EdgeS003G025082F00LogUp_exact q11EdgeS003G025082F00LogY_exact q11EdgeS003G025082F00LogH0_exact q11EdgeS003G025082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F00LogDown = N3.frac (564489300759) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G025082F00LogUp = N3.frac (1128978601519) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G025082F00LogY = N3.frac (14733486871) (1114245114647) := rfl
  have hBridge7 : q11EdgeS003G025082F00LogH0 = N3.frac (1460285921538271830603509787838077064493233025281991741011799143737587512448302228393551847191179053856566108794626588487796) (1460200810380655451203967090663786140895524380900097712485188400347539179771906070303964684194996426329648458651857600964255) := rfl
  have hBridge8 : q11EdgeS003G025082F00LogP6 = N3.frac (104632471841441828562902059473512034168697635415303568326024810502817413398211029803664401239809223701232808493326562047841) (3662426042037042260809338040567627057272880122297374585755341811879231541104386814685368195490319105156398667102295077363668750262730871567103841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (564489300759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 564489300758 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G025082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1114245114647 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114245114646 rfl
  have hInt15 : (0 : Int) * 1114245114647 ≤ (14733486871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14733486871 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G025082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1460200810380655451203967090663786140895524380900097712485188400347539179771906070303964684194996426329648458651857600964255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1627021619370235740937769825117885431893223259045213072701561192434638328009271822615556371679492941959434436225745911645934690223942985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14733486871 : Int) * (1460285921538271830603509787838077064493233025281991741011799143737587512448302228393551847191179053856566108794626588487796 : Int) * (1627021619370235740937769825117885431893223259045213072701561192434638328009271822615556371679492941959434436225745911645934690223942985 : Int) = (21515103452890264140225947465632303903597269046335836388927774940346787483870609948276439561649034817005918681069188476832462109726316 : Int) * 1114245114647 * 1460200810380655451203967090663786140895524380900097712485188400347539179771906070303964684194996426329648458651857600964255 := rfl
  have hBridge21 : (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogH0) = N3.frac (21515103452890264140225947465632303903597269046335836388927774940346787483870609948276439561649034817005918681069188476832462109726316) (1627021619370235740937769825117885431893223259045213072701561192434638328009271822615556371679492941959434436225745911645934690223942985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1627021619370235740937769825117885431893223259045213072701561192434638328009271822615556371679492941959434436225745911645934690223942985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1627021619370235740937769825117885431893223259045213072701561192434638328009271822615556371679492941959434436225745911645934690223942985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (21515103452890264140225947465632303903597269046335836388927774940346787483870609948276439561649034817005918681069188476832462109726316 : Int) * (1627021619370235740937769825117885431893223259045213072701561192434638328009271822615556371679492941959434436225745911645934690223942985 : Int) = (43030206905780528280451894931264607807194538092671672777855549880693574967741219896552879123298069634011837362138376953664924219452632 : Int) * 1 * 1627021619370235740937769825117885431893223259045213072701561192434638328009271822615556371679492941959434436225745911645934690223942985 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogH0)) = N3.frac (43030206905780528280451894931264607807194538092671672777855549880693574967741219896552879123298069634011837362138376953664924219452632) (1627021619370235740937769825117885431893223259045213072701561192434638328009271822615556371679492941959434436225745911645934690223942985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3662426042037042260809338040567627057272880122297374585755341811879231541104386814685368195490319105156398667102295077363668750262730871567103841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4080840325095722595316284940020453947387759547033125526332064970270047055036115979323733228217518119703605881691034765753904821149027771360593851868799059127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14733486871 : Int) * (104632471841441828562902059473512034168697635415303568326024810502817413398211029803664401239809223701232808493326562047841 : Int) * (4080840325095722595316284940020453947387759547033125526332064970270047055036115979323733228217518119703605881691034765753904821149027771360593851868799059127 : Int) = (1541601150156160374841750290911850727685010010560119756410937993163523268812721702499679163356805319946815610450884193047432247395511 : Int) * 1114245114647 * 3662426042037042260809338040567627057272880122297374585755341811879231541104386814685368195490319105156398667102295077363668750262730871567103841 := rfl
  have hBridge31 : (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogP6) = N3.frac (1541601150156160374841750290911850727685010010560119756410937993163523268812721702499679163356805319946815610450884193047432247395511) (4080840325095722595316284940020453947387759547033125526332064970270047055036115979323733228217518119703605881691034765753904821149027771360593851868799059127) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1114245114647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14733486871 : Int) * (14733486871 : Int) * (1241542175514706173934609 : Int) = (217075635377929370641 : Int) * 1114245114647 * 1114245114647 := rfl
  have hBridge36 : (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) = N3.frac (217075635377929370641) (1241542175514706173934609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G025082F00LogY ^ 2) = (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogY) := pow_two q11EdgeS003G025082F00LogY
  have hBridge38 : (q11EdgeS003G025082F00LogY ^ 2) = N3.frac (217075635377929370641) (1241542175514706173934609) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1241542175514706173934609 - (217075635377929370641 : Int) * 1) * (1241542175514706173934609 : Int) = (1241325099879328244563968 : Int) * 1 * 1241542175514706173934609 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G025082F00LogY ^ 2)) = N3.frac (1241325099879328244563968) (1241542175514706173934609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4080840325095722595316284940020453947387759547033125526332064970270047055036115979323733228217518119703605881691034765753904821149027771360593851868799059127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1241542175514706173934609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4080126816506230834750241191073763604763237539424919147631315772596372402288392901908349632495105161810881132967387692228744631306930766096805580065424277504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1241325099879328244563968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1541601150156160374841750290911850727685010010560119756410937993163523268812721702499679163356805319946815610450884193047432247395511 : Int) * 1241542175514706173934609 * (4080126816506230834750241191073763604763237539424919147631315772596372402288392901908349632495105161810881132967387692228744631306930766096805580065424277504 : Int) = (1541601150156160374841750290911850727685010010560119756410937993163523268812721702499679163356805319946815610450884193047432247395511 : Int) * 4080840325095722595316284940020453947387759547033125526332064970270047055036115979323733228217518119703605881691034765753904821149027771360593851868799059127 * (1241325099879328244563968 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogP6) / ((1 : Rat) - (q11EdgeS003G025082F00LogY ^ 2))) = N3.frac (1541601150156160374841750290911850727685010010560119756410937993163523268812721702499679163356805319946815610450884193047432247395511) (4080126816506230834750241191073763604763237539424919147631315772596372402288392901908349632495105161810881132967387692228744631306930766096805580065424277504) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4080126816506230834750241191073763604763237539424919147631315772596372402288392901908349632495105161810881132967387692228744631306930766096805580065424277504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2040063408253115417375120595536881802381618769712459573815657886298186201144196450954174816247552580905440566483693846114372315653465383048402790032712138752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1541601150156160374841750290911850727685010010560119756410937993163523268812721702499679163356805319946815610450884193047432247395511 : Int) * (2040063408253115417375120595536881802381618769712459573815657886298186201144196450954174816247552580905440566483693846114372315653465383048402790032712138752 : Int) = (1541601150156160374841750290911850727685010010560119756410937993163523268812721702499679163356805319946815610450884193047432247395511 : Int) * 1 * 4080126816506230834750241191073763604763237539424919147631315772596372402288392901908349632495105161810881132967387692228744631306930766096805580065424277504 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogP6) / ((1 : Rat) - (q11EdgeS003G025082F00LogY ^ 2)))) = N3.frac (1541601150156160374841750290911850727685010010560119756410937993163523268812721702499679163356805319946815610450884193047432247395511) (2040063408253115417375120595536881802381618769712459573815657886298186201144196450954174816247552580905440566483693846114372315653465383048402790032712138752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G025082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G025082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G025082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G025082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1128978601519 : Int) * 549755813888 - (564489300759 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G025082F00LogUp - q11EdgeS003G025082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1128978601518 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (564489300759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1128978601518 : Int) = (1 : Int) * 1099511627776 * (564489300759 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G025082F00LogUp - q11EdgeS003G025082F00LogDown) / q11EdgeS003G025082F00LogDown) = N3.frac (1) (1128978601518) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1627021619370235740937769825117885431893223259045213072701561192434638328009271822615556371679492941959434436225745911645934690223942985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2040063408253115417375120595536881802381618769712459573815657886298186201144196450954174816247552580905440566483693846114372315653465383048402790032712138752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (336610462361764043866894898263585497392967097002555829679583551239200723188792414407438844680846175849397693469809484608871432082821788202986460355397502894080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((43030206905780528280451894931264607807194538092671672777855549880693574967741219896552879123298069634011837362138376953664924219452632 : Int) * 2040063408253115417375120595536881802381618769712459573815657886298186201144196450954174816247552580905440566483693846114372315653465383048402790032712138752 - (1541601150156160374841750290911850727685010010560119756410937993163523268812721702499679163356805319946815610450884193047432247395511 : Int) * 1627021619370235740937769825117885431893223259045213072701561192434638328009271822615556371679492941959434436225745911645934690223942985) * (336610462361764043866894898263585497392967097002555829679583551239200723188792414407438844680846175849397693469809484608871432082821788202986460355397502894080 : Int) = (8902412647524362373614507860938720025390357023400239122745786309130519388727129049906213028981278342619374715271685624109633684535315519991384093668258067981 : Int) * 1627021619370235740937769825117885431893223259045213072701561192434638328009271822615556371679492941959434436225745911645934690223942985 * 2040063408253115417375120595536881802381618769712459573815657886298186201144196450954174816247552580905440566483693846114372315653465383048402790032712138752 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogP6) / ((1 : Rat) - (q11EdgeS003G025082F00LogY ^ 2))))) = N3.frac (8902412647524362373614507860938720025390357023400239122745786309130519388727129049906213028981278342619374715271685624109633684535315519991384093668258067981) (336610462361764043866894898263585497392967097002555829679583551239200723188792414407438844680846175849397693469809484608871432082821788202986460355397502894080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G025082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (336610462361764043866894898263585497392967097002555829679583551239200723188792414407438844680846175849397693469809484608871432082821788202986460355397502894080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (32101675258804706942262162996634053935333928776031096427877764820022651976470223847144970386585824570598382327061603985678809364587954349802633319415808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((8902412647524362373614507860938720025390357023400239122745786309130519388727129049906213028981278342619374715271685624109633684535315519991384093668258067981 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 336610462361764043866894898263585497392967097002555829679583551239200723188792414407438844680846175849397693469809484608871432082821788202986460355397502894080) * (32101675258804706942262162996634053935333928776031096427877764820022651976470223847144970386585824570598382327061603985678809364587954349802633319415808000000000000000000000 : Int) = (67602557320273720871857661297158541446643275687059473175051292851056830433326445215490783485775790837093922819585496577730495328799352846977808257257124961823954364334519933 : Int) * 336610462361764043866894898263585497392967097002555829679583551239200723188792414407438844680846175849397693469809484608871432082821788202986460355397502894080 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogP6) / ((1 : Rat) - (q11EdgeS003G025082F00LogY ^ 2))))) + ((q11EdgeS003G025082F00LogK : Rat) * L2.lo)) = N3.frac (67602557320273720871857661297158541446643275687059473175051292851056830433326445215490783485775790837093922819585496577730495328799352846977808257257124961823954364334519933) (32101675258804706942262162996634053935333928776031096427877764820022651976470223847144970386585824570598382327061603985678809364587954349802633319415808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1627021619370235740937769825117885431893223259045213072701561192434638328009271822615556371679492941959434436225745911645934690223942985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2040063408253115417375120595536881802381618769712459573815657886298186201144196450954174816247552580905440566483693846114372315653465383048402790032712138752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (336610462361764043866894898263585497392967097002555829679583551239200723188792414407438844680846175849397693469809484608871432082821788202986460355397502894080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((43030206905780528280451894931264607807194538092671672777855549880693574967741219896552879123298069634011837362138376953664924219452632 : Int) * 2040063408253115417375120595536881802381618769712459573815657886298186201144196450954174816247552580905440566483693846114372315653465383048402790032712138752 + (1541601150156160374841750290911850727685010010560119756410937993163523268812721702499679163356805319946815610450884193047432247395511 : Int) * 1627021619370235740937769825117885431893223259045213072701561192434638328009271822615556371679492941959434436225745911645934690223942985) * (336610462361764043866894898263585497392967097002555829679583551239200723188792414407438844680846175849397693469809484608871432082821788202986460355397502894080 : Int) = (8902412647524362373615016589318271558314054800996240033485922362434004228246744659443956991659986540781199609395593369865216133686764311775089746309898586611 : Int) * 1627021619370235740937769825117885431893223259045213072701561192434638328009271822615556371679492941959434436225745911645934690223942985 * 2040063408253115417375120595536881802381618769712459573815657886298186201144196450954174816247552580905440566483693846114372315653465383048402790032712138752 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogP6) / ((1 : Rat) - (q11EdgeS003G025082F00LogY ^ 2))))) = N3.frac (8902412647524362373615016589318271558314054800996240033485922362434004228246744659443956991659986540781199609395593369865216133686764311775089746309898586611) (336610462361764043866894898263585497392967097002555829679583551239200723188792414407438844680846175849397693469809484608871432082821788202986460355397502894080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (336610462361764043866894898263585497392967097002555829679583551239200723188792414407438844680846175849397693469809484608871432082821788202986460355397502894080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1128978601518 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (336610462361764043866894898263585497392967097002555829679583551239200723188792414407438844680846175849397693469809484608871432082821788202986460355397502894080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((8902412647524362373615016589318271558314054800996240033485922362434004228246744659443956991659986540781199609395593369865216133686764311775089746309898586611 : Int) * 1128978601518 + (1 : Int) * 336610462361764043866894898263585497392967097002555829679583551239200723188792414407438844680846175849397693469809484608871432082821788202986460355397502894080) * (336610462361764043866894898263585497392967097002555829679583551239200723188792414407438844680846175849397693469809484608871432082821788202986460355397502894080 : Int) = (8902412647822517238471768487905495015169818311381572481981953352625145591005124786863175904210733326795400901324280177854369258539030766211942057210959645171 : Int) * 336610462361764043866894898263585497392967097002555829679583551239200723188792414407438844680846175849397693469809484608871432082821788202986460355397502894080 * 1128978601518 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogP6) / ((1 : Rat) - (q11EdgeS003G025082F00LogY ^ 2))))) + ((q11EdgeS003G025082F00LogUp - q11EdgeS003G025082F00LogDown) / q11EdgeS003G025082F00LogDown)) = N3.frac (8902412647822517238471768487905495015169818311381572481981953352625145591005124786863175904210733326795400901324280177854369258539030766211942057210959645171) (336610462361764043866894898263585497392967097002555829679583551239200723188792414407438844680846175849397693469809484608871432082821788202986460355397502894080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G025082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (336610462361764043866894898263585497392967097002555829679583551239200723188792414407438844680846175849397693469809484608871432082821788202986460355397502894080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (32101675258804706942262162996634053935333928776031096427877764820022651976470223847144970386585824570598382327061603985678809364587954349802633319415808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((8902412647822517238471768487905495015169818311381572481981953352625145591005124786863175904210733326795400901324280177854369258539030766211942057210959645171 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 336610462361764043866894898263585497392967097002555829679583551239200723188792414407438844680846175849397693469809484608871432082821788202986460355397502894080) * (32101675258804706942262162996634053935333928776031096427877764820022651976470223847144970386585824570598382327061603985678809364587954349802633319415808000000000000000000000 : Int) = (67602557320302155135646560910925408809750970883475573662895289693870540998065362222047729767666262507950240599135584800357460723240303593518561837330592878484163961070111107 : Int) * 336610462361764043866894898263585497392967097002555829679583551239200723188792414407438844680846175849397693469809484608871432082821788202986460355397502894080 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogP6) / ((1 : Rat) - (q11EdgeS003G025082F00LogY ^ 2))))) + ((q11EdgeS003G025082F00LogUp - q11EdgeS003G025082F00LogDown) / q11EdgeS003G025082F00LogDown)) + ((q11EdgeS003G025082F00LogK : Rat) * L2.hi)) = N3.frac (67602557320302155135646560910925408809750970883475573662895289693870540998065362222047729767666262507950240599135584800357460723240303593518561837330592878484163961070111107) (32101675258804706942262162996634053935333928776031096427877764820022651976470223847144970386585824570598382327061603985678809364587954349802633319415808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (32101675258804706942262162996634053935333928776031096427877764820022651976470223847144970386585824570598382327061603985678809364587954349802633319415808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2315449185806 : Int) * 32101675258804706942262162996634053935333928776031096427877764820022651976470223847144970386585824570598382327061603985678809364587954349802633319415808000000000000000000000 ≤ (67602557320273720871857661297158541446643275687059473175051292851056830433326445215490783485775790837093922819585496577730495328799352846977808257257124961823954364334519933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26530379471121919458482246438674342695089777554608441946167906235098740597571761902790559333670795344270366737330603340273672550346362849495466583276673078587370520348459008 rfl
  have hInt114 : (67602557320273720871857661297158541446643275687059473175051292851056830433326445215490783485775790837093922819585496577730495328799352846977808257257124961823954364334519933 : Int) * 1099511627776 < ((2315449185806 : Int)+1) * 32101675258804706942262162996634053935333928776031096427877764820022651976470223847144970386585824570598382327061603985678809364587954349802633319415808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5571295787682787483779916557959711240244151221422654481709858584923911378898461944354411052915029226328015589731000645405136814241591500307166736139134921412629479651540991 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogP6) / ((1 : Rat) - (q11EdgeS003G025082F00LogY ^ 2))))) + ((q11EdgeS003G025082F00LogK : Rat) * L2.lo))) = N3.frac (2315449185806) 1099511627776 := root129_rdn_cert (2315449185806 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (32101675258804706942262162996634053935333928776031096427877764820022651976470223847144970386585824570598382327061603985678809364587954349802633319415808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2315449185808 : Int)-1) * 32101675258804706942262162996634053935333928776031096427877764820022651976470223847144970386585824570598382327061603985678809364587954349802633319415808000000000000000000000 < (67602557320302155135646560910925408809750970883475573662895289693870540998065362222047729767666262507950240599135584800357460723240303593518561837330592878484163961070111107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25692507875462400088886116828871084162878537582318014910197852381690954955898809696829046314729432380319410995250395027586520027824778447971099980239428274673758118747308031 rfl
  have hInt118 : (67602557320302155135646560910925408809750970883475573662895289693870540998065362222047729767666262507950240599135584800357460723240303593518561837330592878484163961070111107 : Int) * 1099511627776 ≤ (2315449185808 : Int) * 32101675258804706942262162996634053935333928776031096427877764820022651976470223847144970386585824570598382327061603985678809364587954349802633319415808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6409167383342306853376046167762969772455391193713081517679912438331697020571414150315924071856392190278971331811208958092289336763175901831533339176379725326241881252691968 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogP6) / ((1 : Rat) - (q11EdgeS003G025082F00LogY ^ 2))))) + ((q11EdgeS003G025082F00LogUp - q11EdgeS003G025082F00LogDown) / q11EdgeS003G025082F00LogDown)) + ((q11EdgeS003G025082F00LogK : Rat) * L2.hi))) = N3.frac (2315449185808) 1099511627776 := root129_rup_cert (2315449185808 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G025082F00LogPositive.lo = N3.frac (1157724592903) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G025082F00LogPositive.hi = N3.frac (144715574113) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2315449185806 : Int) * 549755813888 = (1157724592903 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogP6) / ((1 : Rat) - (q11EdgeS003G025082F00LogY ^ 2))))) + ((q11EdgeS003G025082F00LogK : Rat) * L2.lo))) = q11EdgeS003G025082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2315449185808 : Int) * 68719476736 = (144715574113 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082F00LogY * q11EdgeS003G025082F00LogP6) / ((1 : Rat) - (q11EdgeS003G025082F00LogY ^ 2))))) + ((q11EdgeS003G025082F00LogUp - q11EdgeS003G025082F00LogDown) / q11EdgeS003G025082F00LogDown)) + ((q11EdgeS003G025082F00LogK : Rat) * L2.hi))) = q11EdgeS003G025082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G025082F00LogValue : QI := ⟨((1157724592903 : Rat) / 549755813888), ((144715574113 : Rat) / 68719476736)⟩
theorem q11EdgeS003G025082F00LogValue_exact : logI q11EdgeS003G025082F00LogArgument = q11EdgeS003G025082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G025082F00LogArgument q11EdgeS003G025082F00LogK q11EdgeS003G025082F00LogPositive q11EdgeS003G025082F00LogValue q11EdgeS003G025082F00LogK_exact q11EdgeS003G025082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F00LogArgument = N3.frac (215708709981995202442523421776158801229408521) (26259823981464991623302801929116738025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26259823981464991623302801929116738025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26259823981464991623302801929116738024999999 rfl
  have hInt7 : (0 : Int) * 26259823981464991623302801929116738025000000 < (215708709981995202442523421776158801229408521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215708709981995202442523421776158801229408520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G025082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082F00LogPositive.lo = N3.frac (1157724592903) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G025082F00LogPositive.hi = N3.frac (144715574113) (68719476736) := rfl
  have hBridge11 : q11EdgeS003G025082F00LogValue.lo = N3.frac (1157724592903) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G025082F00LogValue.hi = N3.frac (144715574113) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1157724592903 : Int) * 549755813888 = (1157724592903 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G025082F00LogPositive.lo = q11EdgeS003G025082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (144715574113 : Int) * 68719476736 = (144715574113 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS003G025082F00LogPositive.hi = q11EdgeS003G025082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G025082F00AtanMagnitude : Rat := ((14575527018698746318461 : Rat) / 1806300669650000000000)
def q11EdgeS003G025082F00AtanReduced : Rat := ((1806300669650000000000 : Rat) / 14575527018698746318461)
def q11EdgeS003G025082F00AtanRatio : Rat := ((1806300669650000000000 : Rat) / 14575527018698746318461)
def q11EdgeS003G025082F00AtanDown : Rat := ((136259127165 : Rat) / 1099511627776)
def q11EdgeS003G025082F00AtanUp : Rat := ((68129563583 : Rat) / 549755813888)
def q11EdgeS003G025082F00AtanIndex : Nat := 0
theorem q11EdgeS003G025082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G025082F00AtanArgument = q11EdgeS003G025082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G025082F00AtanArgument = N3.frac (14575527018698746318461) (1806300669650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt5 : (0 : Int) * 1806300669650000000000 ≤ (14575527018698746318461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14575527018698746318461 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G025082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G025082F00AtanMagnitude = N3.frac (14575527018698746318461) (1806300669650000000000) := rfl
  have hInt8 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14575527018698746318461 : Int) * 1806300669650000000000 = (14575527018698746318461 : Int) * 1806300669650000000000 := rfl
  have hBridge11 : q11EdgeS003G025082F00AtanArgument = q11EdgeS003G025082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G025082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G025082F00AtanMagnitude = q11EdgeS003G025082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G025082F00AtanMagnitude = N3.frac (14575527018698746318461) (1806300669650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt5 : (1 : Int) * 1806300669650000000000 < (14575527018698746318461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12769226349048746318460 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G025082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14575527018698746318461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14575527018698746318461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1806300669650000000000 * (14575527018698746318461 : Int) = (1806300669650000000000 : Int) * 1 * (14575527018698746318461 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G025082F00AtanMagnitude) = N3.frac (1806300669650000000000) (14575527018698746318461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G025082F00AtanReduced = N3.frac (1806300669650000000000) (14575527018698746318461) := rfl
  have hInt14 : (14575527018698746318461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14575527018698746318461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1806300669650000000000 : Int) * 14575527018698746318461 = (1806300669650000000000 : Int) * 14575527018698746318461 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G025082F00AtanMagnitude) = q11EdgeS003G025082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G025082F00AtanIndex_exact : atIdx q11EdgeS003G025082F00AtanReduced = q11EdgeS003G025082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G025082F00AtanReduced = N3.frac (1806300669650000000000) (14575527018698746318461) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14575527018698746318461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14575527018698746318460 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1806300669650000000000 : Int) * 8 < (1 : Int) * 14575527018698746318461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125121661498746318460 rfl
  have hBridge13 : q11EdgeS003G025082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G025082F00AtanIndex]
theorem q11EdgeS003G025082F00AtanRatio_exact : (q11EdgeS003G025082F00AtanReduced - (q11EdgeS003G025082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G025082F00AtanReduced * ((q11EdgeS003G025082F00AtanIndex : Rat) / 4)) = q11EdgeS003G025082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G025082F00AtanReduced = N3.frac (1806300669650000000000) (14575527018698746318461) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G025082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G025082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G025082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G025082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14575527018698746318461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14575527018698746318461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1806300669650000000000 : Int) * 1 - (0 : Int) * 14575527018698746318461) * (14575527018698746318461 : Int) = (1806300669650000000000 : Int) * 14575527018698746318461 * 1 := rfl
  have hBridge16 : (q11EdgeS003G025082F00AtanReduced - ((q11EdgeS003G025082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1806300669650000000000) (14575527018698746318461) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14575527018698746318461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1806300669650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14575527018698746318461 * 1 := rfl
  have hBridge22 : (q11EdgeS003G025082F00AtanReduced * ((q11EdgeS003G025082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G025082F00AtanReduced * ((q11EdgeS003G025082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14575527018698746318461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14575527018698746318461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1806300669650000000000 : Int) * 1 * (14575527018698746318461 : Int) = (1806300669650000000000 : Int) * 14575527018698746318461 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082F00AtanReduced - ((q11EdgeS003G025082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082F00AtanReduced * ((q11EdgeS003G025082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1806300669650000000000) (14575527018698746318461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G025082F00AtanRatio = N3.frac (1806300669650000000000) (14575527018698746318461) := rfl
  have hInt35 : (14575527018698746318461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14575527018698746318461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1806300669650000000000 : Int) * 14575527018698746318461 = (1806300669650000000000 : Int) * 14575527018698746318461 := rfl
  have hBridge38 : ((q11EdgeS003G025082F00AtanReduced - ((q11EdgeS003G025082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082F00AtanReduced * ((q11EdgeS003G025082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G025082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G025082F00AtanDown_exact : rdn q11EdgeS003G025082F00AtanRatio = q11EdgeS003G025082F00AtanDown := by
  have hBridge1 : q11EdgeS003G025082F00AtanRatio = N3.frac (1806300669650000000000) (14575527018698746318461) := rfl
  have hInt2 : 0 < (14575527018698746318461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (136259127165 : Int) * 14575527018698746318461 ≤ (1806300669650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1984532765147013906935 rfl
  have hInt4 : (1806300669650000000000 : Int) * 1099511627776 < ((136259127165 : Int)+1) * 14575527018698746318461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12590994253551732411525 rfl
  have hBridge5 : (rdn q11EdgeS003G025082F00AtanRatio) = N3.frac (136259127165) 1099511627776 := root129_rdn_cert (136259127165 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082F00AtanDown = N3.frac (136259127165) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136259127165 : Int) * 1099511627776 = (136259127165 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G025082F00AtanRatio) = q11EdgeS003G025082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G025082F00AtanUp_exact : rup q11EdgeS003G025082F00AtanRatio = q11EdgeS003G025082F00AtanUp := by
  have hBridge1 : q11EdgeS003G025082F00AtanRatio = N3.frac (1806300669650000000000) (14575527018698746318461) := rfl
  have hInt2 : 0 < (14575527018698746318461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((136259127166 : Int)-1) * 14575527018698746318461 < (1806300669650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1984532765147013906934 rfl
  have hInt4 : (1806300669650000000000 : Int) * 1099511627776 ≤ (136259127166 : Int) * 14575527018698746318461 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12590994253551732411526 rfl
  have hBridge5 : (rup q11EdgeS003G025082F00AtanRatio) = N3.frac (136259127166) 1099511627776 := root129_rup_cert (136259127166 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082F00AtanUp = N3.frac (68129563583) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136259127166 : Int) * 549755813888 = (68129563583 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G025082F00AtanRatio) = q11EdgeS003G025082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G025082F00AtanH0 : Rat := ((28260661734352342732708191441902953682742112546591495724449407863801620269038788471571049254987806151068710040889185524311 : Rat) / (11 * 2 ^ 400))
def q11EdgeS003G025082F00AtanH1 : Rat := ((23281696382081367757682066583967484057040491910729096026812655406349855605725585917093189228007651 : Rat) / (33 * 2 ^ 320))
def q11EdgeS003G025082F00AtanH2 : Rat := ((19224628529668006689718441151675596376588964307919208432907793472336905411 : Rat) / (55 * 2 ^ 240))
def q11EdgeS003G025082F00AtanH3 : Rat := ((15886896609749333040195001314702603095831664352311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G025082F00AtanH4 : Rat := ((13131085068139012153332911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G025082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082F00AtanP1 : Rat := ((18566549735767640937225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G025082F00AtanP2 : Rat := ((344716769090733457504809223379253676390700625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G025082F00AtanP3 : Rat := ((6400201038076232170093533989939294612069213119323668658049393265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G025082F00AtanP4 : Rat := ((118829650892354049630745835200168199093749970479101587257820654919591022646141978375390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G025082F00AtanP5 : Rat := ((2206256623376797098279027154633106446948313266384988020918163081993437713072544507015765166925734917250478515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G025082F00AtanP6 : Rat := ((40962573327792079872329068942752679364358780068645776684696968518720060856672894299871929100588341953146498536750602257189101806640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G025082F00AtanH6_exact : hsum (-q11EdgeS003G025082F00AtanDown ^ 2) 6 0 = q11EdgeS003G025082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G025082F00AtanDown = N3.frac (136259127165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136259127165 : Int) * (136259127165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18566549735767640937225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F00AtanDown ^ 2) = (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) := pow_two q11EdgeS003G025082F00AtanDown
  have hBridge8 : (q11EdgeS003G025082F00AtanDown ^ 2) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F00AtanDown ^ 2)) = N3.frac (-18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G025082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G025082F00AtanH5_exact : hsum (-q11EdgeS003G025082F00AtanDown ^ 2) 5 1 = q11EdgeS003G025082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G025082F00AtanDown = N3.frac (136259127165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136259127165 : Int) * (136259127165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18566549735767640937225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F00AtanDown ^ 2) = (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) := pow_two q11EdgeS003G025082F00AtanDown
  have hBridge8 : (q11EdgeS003G025082F00AtanDown ^ 2) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F00AtanDown ^ 2)) = N3.frac (-18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-18566549735767640937225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F00AtanDown ^ 2)) * q11EdgeS003G025082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082F00AtanDown ^ 2)) * q11EdgeS003G025082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082F00AtanDown ^ 2)) * q11EdgeS003G025082F00AtanH6)) = q11EdgeS003G025082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F00AtanDown ^ 2) 5 0 q11EdgeS003G025082F00AtanH6 q11EdgeS003G025082F00AtanH5 q11EdgeS003G025082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_70bd0f15031e8411 : q11EdgeS003G025082F00AtanH4 = N3.frac (13131085068139012153332911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G025082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F00AtanH4_exact : hsum (-q11EdgeS003G025082F00AtanDown ^ 2) 4 2 = q11EdgeS003G025082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G025082F00AtanDown = N3.frac (136259127165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136259127165 : Int) * (136259127165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18566549735767640937225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F00AtanDown ^ 2) = (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) := pow_two q11EdgeS003G025082F00AtanDown
  have hBridge8 : (q11EdgeS003G025082F00AtanDown ^ 2) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F00AtanDown ^ 2)) = N3.frac (-18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F00AtanH4 = N3.frac (13131085068139012153332911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_70bd0f15031e8411
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18566549735767640937225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-18566549735767640937225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F00AtanDown ^ 2)) * q11EdgeS003G025082F00AtanH5) = N3.frac (-18566549735767640937225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-18566549735767640937225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13131085068139012153332911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082F00AtanDown ^ 2)) * q11EdgeS003G025082F00AtanH5)) = N3.frac (13131085068139012153332911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13131085068139012153332911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13131085068139012153332911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082F00AtanDown ^ 2)) * q11EdgeS003G025082F00AtanH5)) = q11EdgeS003G025082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F00AtanDown ^ 2) 4 1 q11EdgeS003G025082F00AtanH5 q11EdgeS003G025082F00AtanH4 q11EdgeS003G025082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b316fff51a469fad : q11EdgeS003G025082F00AtanH3 = N3.frac (15886896609749333040195001314702603095831664352311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G025082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F00AtanH3_exact : hsum (-q11EdgeS003G025082F00AtanDown ^ 2) 3 3 = q11EdgeS003G025082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G025082F00AtanDown = N3.frac (136259127165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136259127165 : Int) * (136259127165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18566549735767640937225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F00AtanDown ^ 2) = (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) := pow_two q11EdgeS003G025082F00AtanDown
  have hBridge8 : (q11EdgeS003G025082F00AtanDown ^ 2) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F00AtanDown ^ 2)) = N3.frac (-18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F00AtanH3 = N3.frac (15886896609749333040195001314702603095831664352311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b316fff51a469fad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F00AtanH4 = N3.frac (13131085068139012153332911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_70bd0f15031e8411
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18566549735767640937225 : Int) * (13131085068139012153332911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-27088771555799865720790263596644302911941945775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F00AtanDown ^ 2)) * q11EdgeS003G025082F00AtanH4) = N3.frac (-27088771555799865720790263596644302911941945775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-27088771555799865720790263596644302911941945775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15886896609749333040195001314702603095831664352311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082F00AtanDown ^ 2)) * q11EdgeS003G025082F00AtanH4)) = N3.frac (15886896609749333040195001314702603095831664352311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15886896609749333040195001314702603095831664352311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15886896609749333040195001314702603095831664352311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082F00AtanDown ^ 2)) * q11EdgeS003G025082F00AtanH4)) = q11EdgeS003G025082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F00AtanDown ^ 2) 3 2 q11EdgeS003G025082F00AtanH4 q11EdgeS003G025082F00AtanH3 q11EdgeS003G025082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_461074fca81ada45 : q11EdgeS003G025082F00AtanH2 = N3.frac (19224628529668006689718441151675596376588964307919208432907793472336905411) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G025082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F00AtanH2_exact : hsum (-q11EdgeS003G025082F00AtanDown ^ 2) 2 4 = q11EdgeS003G025082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G025082F00AtanDown = N3.frac (136259127165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136259127165 : Int) * (136259127165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18566549735767640937225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F00AtanDown ^ 2) = (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) := pow_two q11EdgeS003G025082F00AtanDown
  have hBridge8 : (q11EdgeS003G025082F00AtanDown ^ 2) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F00AtanDown ^ 2)) = N3.frac (-18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F00AtanH2 = N3.frac (19224628529668006689718441151675596376588964307919208432907793472336905411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_461074fca81ada45
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F00AtanH3 = N3.frac (15886896609749333040195001314702603095831664352311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b316fff51a469fad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18566549735767640937225 : Int) * (15886896609749333040195001314702603095831664352311 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-42137836578844187139566271299301459502671711542520021285974948376382425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F00AtanDown ^ 2)) * q11EdgeS003G025082F00AtanH3) = N3.frac (-42137836578844187139566271299301459502671711542520021285974948376382425) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-42137836578844187139566271299301459502671711542520021285974948376382425 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19224628529668006689718441151675596376588964307919208432907793472336905411 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082F00AtanDown ^ 2)) * q11EdgeS003G025082F00AtanH3)) = N3.frac (19224628529668006689718441151675596376588964307919208432907793472336905411) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19224628529668006689718441151675596376588964307919208432907793472336905411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19224628529668006689718441151675596376588964307919208432907793472336905411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082F00AtanDown ^ 2)) * q11EdgeS003G025082F00AtanH3)) = q11EdgeS003G025082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F00AtanDown ^ 2) 2 3 q11EdgeS003G025082F00AtanH3 q11EdgeS003G025082F00AtanH2 q11EdgeS003G025082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1aa566aacde933a9 : q11EdgeS003G025082F00AtanH1 = N3.frac (23281696382081367757682066583967484057040491910729096026812655406349855605725585917093189228007651) (((33 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G025082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F00AtanH1_exact : hsum (-q11EdgeS003G025082F00AtanDown ^ 2) 1 5 = q11EdgeS003G025082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G025082F00AtanDown = N3.frac (136259127165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136259127165 : Int) * (136259127165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18566549735767640937225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F00AtanDown ^ 2) = (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) := pow_two q11EdgeS003G025082F00AtanDown
  have hBridge8 : (q11EdgeS003G025082F00AtanDown ^ 2) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F00AtanDown ^ 2)) = N3.frac (-18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F00AtanH1 = N3.frac (23281696382081367757682066583967484057040491910729096026812655406349855605725585917093189228007651) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1aa566aacde933a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F00AtanH2 = N3.frac (19224628529668006689718441151675596376588964307919208432907793472336905411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_461074fca81ada45
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18566549735767640937225 : Int) * (19224628529668006689718441151675596376588964307919208432907793472336905411 : Int) * (((11 * 2 ^ 320 : Nat) : Int) : Int) = (-71387004349547716221057394632529734529752611731361480868267426564853792620486711053131242764895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F00AtanDown ^ 2)) * q11EdgeS003G025082F00AtanH2) = N3.frac (-71387004349547716221057394632529734529752611731361480868267426564853792620486711053131242764895) (((11 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 320 : Nat) : Int) + (-71387004349547716221057394632529734529752611731361480868267426564853792620486711053131242764895 : Int) * 3) * (((33 * 2 ^ 320 : Nat) : Int) : Int) = (23281696382081367757682066583967484057040491910729096026812655406349855605725585917093189228007651 : Int) * 3 * ((11 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082F00AtanDown ^ 2)) * q11EdgeS003G025082F00AtanH2)) = N3.frac (23281696382081367757682066583967484057040491910729096026812655406349855605725585917093189228007651) (((33 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (23281696382081367757682066583967484057040491910729096026812655406349855605725585917093189228007651 : Int) * ((33 * 2 ^ 320 : Nat) : Int) = (23281696382081367757682066583967484057040491910729096026812655406349855605725585917093189228007651 : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082F00AtanDown ^ 2)) * q11EdgeS003G025082F00AtanH2)) = q11EdgeS003G025082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F00AtanDown ^ 2) 1 4 q11EdgeS003G025082F00AtanH2 q11EdgeS003G025082F00AtanH1 q11EdgeS003G025082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6dc3166ab75ba6e7 : q11EdgeS003G025082F00AtanH0 = N3.frac (28260661734352342732708191441902953682742112546591495724449407863801620269038788471571049254987806151068710040889185524311) (((11 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G025082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F00AtanH0_exact : hsum (-q11EdgeS003G025082F00AtanDown ^ 2) 0 6 = q11EdgeS003G025082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G025082F00AtanDown = N3.frac (136259127165) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136259127165 : Int) * (136259127165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18566549735767640937225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F00AtanDown ^ 2) = (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) := pow_two q11EdgeS003G025082F00AtanDown
  have hBridge8 : (q11EdgeS003G025082F00AtanDown ^ 2) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F00AtanDown ^ 2)) = N3.frac (-18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F00AtanH0 = N3.frac (28260661734352342732708191441902953682742112546591495724449407863801620269038788471571049254987806151068710040889185524311) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6dc3166ab75ba6e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F00AtanH1 = N3.frac (23281696382081367757682066583967484057040491910729096026812655406349855605725585917093189228007651) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1aa566aacde933a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18566549735767640937225 : Int) * (23281696382081367757682066583967484057040491910729096026812655406349855605725585917093189228007651 : Int) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (-144086924603651753506919450130176934884651174529962916687845058145503573146464669355049631093709994726224850811036902825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F00AtanDown ^ 2)) * q11EdgeS003G025082F00AtanH1) = N3.frac (-144086924603651753506919450130176934884651174529962916687845058145503573146464669355049631093709994726224850811036902825) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 400 : Nat) : Int) + (-144086924603651753506919450130176934884651174529962916687845058145503573146464669355049631093709994726224850811036902825 : Int) * 1) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (28260661734352342732708191441902953682742112546591495724449407863801620269038788471571049254987806151068710040889185524311 : Int) * 1 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082F00AtanDown ^ 2)) * q11EdgeS003G025082F00AtanH1)) = N3.frac (28260661734352342732708191441902953682742112546591495724449407863801620269038788471571049254987806151068710040889185524311) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (28260661734352342732708191441902953682742112546591495724449407863801620269038788471571049254987806151068710040889185524311 : Int) * ((11 * 2 ^ 400 : Nat) : Int) = (28260661734352342732708191441902953682742112546591495724449407863801620269038788471571049254987806151068710040889185524311 : Int) * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082F00AtanDown ^ 2)) * q11EdgeS003G025082F00AtanH1)) = q11EdgeS003G025082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F00AtanDown ^ 2) 0 5 q11EdgeS003G025082F00AtanH1 q11EdgeS003G025082F00AtanH0 q11EdgeS003G025082F00AtanH1_exact hBridge33
theorem q11EdgeS003G025082F00AtanP0_exact : (q11EdgeS003G025082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G025082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G025082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fa571271523e4ca1 : q11EdgeS003G025082F00AtanP1 = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G025082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F00AtanP1_exact : (q11EdgeS003G025082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G025082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G025082F00AtanP1 = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa571271523e4ca1
  have hBridge2 : q11EdgeS003G025082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082F00AtanDown = N3.frac (136259127165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136259127165 : Int) * (136259127165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18566549735767640937225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F00AtanDown ^ 2) = (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) := pow_two q11EdgeS003G025082F00AtanDown
  have hBridge10 : (q11EdgeS003G025082F00AtanDown ^ 2) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18566549735767640937225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18566549735767640937225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F00AtanP0 * (q11EdgeS003G025082F00AtanDown ^ 2)) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18566549735767640937225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (18566549735767640937225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F00AtanP0 * (q11EdgeS003G025082F00AtanDown ^ 2)) = q11EdgeS003G025082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F00AtanDown ^ 2) 0 q11EdgeS003G025082F00AtanP0 q11EdgeS003G025082F00AtanP1 q11EdgeS003G025082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_552bed5d349fb202 : q11EdgeS003G025082F00AtanP2 = N3.frac (344716769090733457504809223379253676390700625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G025082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F00AtanP2_exact : (q11EdgeS003G025082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G025082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G025082F00AtanP2 = N3.frac (344716769090733457504809223379253676390700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_552bed5d349fb202
  have hBridge2 : q11EdgeS003G025082F00AtanP1 = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa571271523e4ca1
  have hBridge3 : q11EdgeS003G025082F00AtanDown = N3.frac (136259127165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136259127165 : Int) * (136259127165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18566549735767640937225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F00AtanDown ^ 2) = (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) := pow_two q11EdgeS003G025082F00AtanDown
  have hBridge10 : (q11EdgeS003G025082F00AtanDown ^ 2) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18566549735767640937225 : Int) * (18566549735767640937225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (344716769090733457504809223379253676390700625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F00AtanP1 * (q11EdgeS003G025082F00AtanDown ^ 2)) = N3.frac (344716769090733457504809223379253676390700625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (344716769090733457504809223379253676390700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (344716769090733457504809223379253676390700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F00AtanP1 * (q11EdgeS003G025082F00AtanDown ^ 2)) = q11EdgeS003G025082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F00AtanDown ^ 2) 1 q11EdgeS003G025082F00AtanP1 q11EdgeS003G025082F00AtanP2 q11EdgeS003G025082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c691c42b61c8f63e : q11EdgeS003G025082F00AtanP3 = N3.frac (6400201038076232170093533989939294612069213119323668658049393265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G025082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F00AtanP3_exact : (q11EdgeS003G025082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G025082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G025082F00AtanP3 = N3.frac (6400201038076232170093533989939294612069213119323668658049393265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c691c42b61c8f63e
  have hBridge2 : q11EdgeS003G025082F00AtanP2 = N3.frac (344716769090733457504809223379253676390700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_552bed5d349fb202
  have hBridge3 : q11EdgeS003G025082F00AtanDown = N3.frac (136259127165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136259127165 : Int) * (136259127165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18566549735767640937225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F00AtanDown ^ 2) = (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) := pow_two q11EdgeS003G025082F00AtanDown
  have hBridge10 : (q11EdgeS003G025082F00AtanDown ^ 2) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (344716769090733457504809223379253676390700625 : Int) * (18566549735767640937225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6400201038076232170093533989939294612069213119323668658049393265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F00AtanP2 * (q11EdgeS003G025082F00AtanDown ^ 2)) = N3.frac (6400201038076232170093533989939294612069213119323668658049393265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6400201038076232170093533989939294612069213119323668658049393265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6400201038076232170093533989939294612069213119323668658049393265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F00AtanP2 * (q11EdgeS003G025082F00AtanDown ^ 2)) = q11EdgeS003G025082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F00AtanDown ^ 2) 2 q11EdgeS003G025082F00AtanP2 q11EdgeS003G025082F00AtanP3 q11EdgeS003G025082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0e604a1c1ee16c52 : q11EdgeS003G025082F00AtanP4 = N3.frac (118829650892354049630745835200168199093749970479101587257820654919591022646141978375390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G025082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F00AtanP4_exact : (q11EdgeS003G025082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G025082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G025082F00AtanP4 = N3.frac (118829650892354049630745835200168199093749970479101587257820654919591022646141978375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0e604a1c1ee16c52
  have hBridge2 : q11EdgeS003G025082F00AtanP3 = N3.frac (6400201038076232170093533989939294612069213119323668658049393265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c691c42b61c8f63e
  have hBridge3 : q11EdgeS003G025082F00AtanDown = N3.frac (136259127165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136259127165 : Int) * (136259127165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18566549735767640937225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F00AtanDown ^ 2) = (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) := pow_two q11EdgeS003G025082F00AtanDown
  have hBridge10 : (q11EdgeS003G025082F00AtanDown ^ 2) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6400201038076232170093533989939294612069213119323668658049393265625 : Int) * (18566549735767640937225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (118829650892354049630745835200168199093749970479101587257820654919591022646141978375390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F00AtanP3 * (q11EdgeS003G025082F00AtanDown ^ 2)) = N3.frac (118829650892354049630745835200168199093749970479101587257820654919591022646141978375390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118829650892354049630745835200168199093749970479101587257820654919591022646141978375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (118829650892354049630745835200168199093749970479101587257820654919591022646141978375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F00AtanP3 * (q11EdgeS003G025082F00AtanDown ^ 2)) = q11EdgeS003G025082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F00AtanDown ^ 2) 3 q11EdgeS003G025082F00AtanP3 q11EdgeS003G025082F00AtanP4 q11EdgeS003G025082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e2bd69345f287bb4 : q11EdgeS003G025082F00AtanP5 = N3.frac (2206256623376797098279027154633106446948313266384988020918163081993437713072544507015765166925734917250478515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G025082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F00AtanP5_exact : (q11EdgeS003G025082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G025082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G025082F00AtanP5 = N3.frac (2206256623376797098279027154633106446948313266384988020918163081993437713072544507015765166925734917250478515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e2bd69345f287bb4
  have hBridge2 : q11EdgeS003G025082F00AtanP4 = N3.frac (118829650892354049630745835200168199093749970479101587257820654919591022646141978375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0e604a1c1ee16c52
  have hBridge3 : q11EdgeS003G025082F00AtanDown = N3.frac (136259127165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136259127165 : Int) * (136259127165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18566549735767640937225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F00AtanDown ^ 2) = (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) := pow_two q11EdgeS003G025082F00AtanDown
  have hBridge10 : (q11EdgeS003G025082F00AtanDown ^ 2) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118829650892354049630745835200168199093749970479101587257820654919591022646141978375390625 : Int) * (18566549735767640937225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2206256623376797098279027154633106446948313266384988020918163081993437713072544507015765166925734917250478515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F00AtanP4 * (q11EdgeS003G025082F00AtanDown ^ 2)) = N3.frac (2206256623376797098279027154633106446948313266384988020918163081993437713072544507015765166925734917250478515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2206256623376797098279027154633106446948313266384988020918163081993437713072544507015765166925734917250478515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2206256623376797098279027154633106446948313266384988020918163081993437713072544507015765166925734917250478515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F00AtanP4 * (q11EdgeS003G025082F00AtanDown ^ 2)) = q11EdgeS003G025082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F00AtanDown ^ 2) 4 q11EdgeS003G025082F00AtanP4 q11EdgeS003G025082F00AtanP5 q11EdgeS003G025082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f39a91b92c1d0ab5 : q11EdgeS003G025082F00AtanP6 = N3.frac (40962573327792079872329068942752679364358780068645776684696968518720060856672894299871929100588341953146498536750602257189101806640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G025082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F00AtanP6_exact : (q11EdgeS003G025082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G025082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G025082F00AtanP6 = N3.frac (40962573327792079872329068942752679364358780068645776684696968518720060856672894299871929100588341953146498536750602257189101806640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f39a91b92c1d0ab5
  have hBridge2 : q11EdgeS003G025082F00AtanP5 = N3.frac (2206256623376797098279027154633106446948313266384988020918163081993437713072544507015765166925734917250478515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e2bd69345f287bb4
  have hBridge3 : q11EdgeS003G025082F00AtanDown = N3.frac (136259127165) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136259127165 : Int) * (136259127165 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18566549735767640937225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F00AtanDown ^ 2) = (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanDown) := pow_two q11EdgeS003G025082F00AtanDown
  have hBridge10 : (q11EdgeS003G025082F00AtanDown ^ 2) = N3.frac (18566549735767640937225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2206256623376797098279027154633106446948313266384988020918163081993437713072544507015765166925734917250478515625 : Int) * (18566549735767640937225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (40962573327792079872329068942752679364358780068645776684696968518720060856672894299871929100588341953146498536750602257189101806640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F00AtanP5 * (q11EdgeS003G025082F00AtanDown ^ 2)) = N3.frac (40962573327792079872329068942752679364358780068645776684696968518720060856672894299871929100588341953146498536750602257189101806640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40962573327792079872329068942752679364358780068645776684696968518720060856672894299871929100588341953146498536750602257189101806640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (40962573327792079872329068942752679364358780068645776684696968518720060856672894299871929100588341953146498536750602257189101806640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F00AtanP5 * (q11EdgeS003G025082F00AtanDown ^ 2)) = q11EdgeS003G025082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F00AtanDown ^ 2) 5 q11EdgeS003G025082F00AtanP5 q11EdgeS003G025082F00AtanP6 q11EdgeS003G025082F00AtanP5_exact hBridge19
def q11EdgeS003G025082F00AtanSeries : QI := ⟨((60518887354974349118679868837317430461625778937045263860518520634516736431203913611195784504658226846133723073122223303905418213475940258549497411970657235345 : Rat) / (143 * 2 ^ 520)), ((60518887355543552700112755407685076384021726686505671351324884700011242835973751895863741464686157381143482906173305005807638268804747967959145512362718449263 : Rat) / (143 * 2 ^ 520))⟩
def q11EdgeS003G025082F00AtanShifted : QI := ⟨((60518887354974349118679868837317430461625778937045263860518520634516736431203913611195784504658226846133723073122223303905418213475940258549497411970657235345 : Rat) / (143 * 2 ^ 520)), ((60518887355543552700112755407685076384021726686505671351324884700011242835973751895863741464686157381143482906173305005807638268804747967959145512362718449263 : Rat) / (143 * 2 ^ 520))⟩
def q11EdgeS003G025082F00AtanPositive : QI := ⟨((67756637332742394701003373635278453967008295669787437725966333579783097693225934877444112063446478228997348385623343630113631670399482608016744223600183252360069466221687489 : Rat) / (13637542724609375 * 2 ^ 520)), ((67756637332796678184879320799228834186992538803821785790959256094249930625567353999312893024301255810559731551420343724079791823469099127578313362232190843043147775768546623 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS003G025082F00AtanValue : QI := ⟨((1591540891841 : Rat) / 1099511627776), ((1591540891843 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f2957cf7481fb736 : q11EdgeS003G025082F00AtanSeries.lo = N3.frac (60518887354974349118679868837317430461625778937045263860518520634516736431203913611195784504658226846133723073122223303905418213475940258549497411970657235345) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_996aa759557d057f : q11EdgeS003G025082F00AtanSeries.hi = N3.frac (60518887355543552700112755407685076384021726686505671351324884700011242835973751895863741464686157381143482906173305005807638268804747967959145512362718449263) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F00AtanSeries_exact : atser q11EdgeS003G025082F00AtanRatio = q11EdgeS003G025082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G025082F00AtanRatio q11EdgeS003G025082F00AtanDown q11EdgeS003G025082F00AtanUp q11EdgeS003G025082F00AtanH0 q11EdgeS003G025082F00AtanP6 q11EdgeS003G025082F00AtanSeries
    q11EdgeS003G025082F00AtanDown_exact q11EdgeS003G025082F00AtanUp_exact q11EdgeS003G025082F00AtanH0_exact q11EdgeS003G025082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F00AtanDown = N3.frac (136259127165) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G025082F00AtanUp = N3.frac (68129563583) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G025082F00AtanH0 = N3.frac (28260661734352342732708191441902953682742112546591495724449407863801620269038788471571049254987806151068710040889185524311) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6dc3166ab75ba6e7
  have hBridge7 : q11EdgeS003G025082F00AtanP6 = N3.frac (40962573327792079872329068942752679364358780068645776684696968518720060856672894299871929100588341953146498536750602257189101806640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f39a91b92c1d0ab5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (136259127165 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136259127165 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G025082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (136259127165 : Int) * (28260661734352342732708191441902953682742112546591495724449407863801620269038788471571049254987806151068710040889185524311 : Int) * (((11 * 2 ^ 440 : Nat) : Int) : Int) = (3850773101028165317331749062519419275445862579386752603225305665722695976571997790665335587767861988862840562114031880030369748008315 : Int) * 1099511627776 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanH0) = N3.frac (3850773101028165317331749062519419275445862579386752603225305665722695976571997790665335587767861988862840562114031880030369748008315) (((11 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (136259127165 : Int) * (40962573327792079872329068942752679364358780068645776684696968518720060856672894299871929100588341953146498536750602257189101806640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5581524488077258240003523569796589442652634382057872314620316342882278455305930743214852830530930962510293215993586738852665858523176163330078125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanP6) = N3.frac (5581524488077258240003523569796589442652634382057872314620316342882278455305930743214852830530930962510293215993586738852665858523176163330078125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5581524488077258240003523569796589442652634382057872314620316342882278455305930743214852830530930962510293215993586738852665858523176163330078125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5581524488077258240003523569796589442652634382057872314620316342882278455305930743214852830530930962510293215993586738852665858523176163330078125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanP6) / (13 : Rat)) = N3.frac (5581524488077258240003523569796589442652634382057872314620316342882278455305930743214852830530930962510293215993586738852665858523176163330078125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((3850773101028165317331749062519419275445862579386752603225305665722695976571997790665335587767861988862840562114031880030369748008315 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5581524488077258240003523569796589442652634382057872314620316342882278455305930743214852830530930962510293215993586738852665858523176163330078125 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (60518887354974349118679868837317430461625778937045263860518520634516736431203913611195784504658226846133723073122223303905418213475940258549497411970657235345 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanH0) - ((q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanP6) / (13 : Rat))) = N3.frac (60518887354974349118679868837317430461625778937045263860518520634516736431203913611195784504658226846133723073122223303905418213475940258549497411970657235345) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((3850773101028165317331749062519419275445862579386752603225305665722695976571997790665335587767861988862840562114031880030369748008315 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5581524488077258240003523569796589442652634382057872314620316342882278455305930743214852830530930962510293215993586738852665858523176163330078125 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (60518887355097142657417568518597507980161303904783621816923793825438383390747323737212514981008953608405403554297449754657277121730698907437007287563918954095 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanH0) + ((q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanP6) / (13 : Rat))) = N3.frac (60518887355097142657417568518597507980161303904783621816923793825438383390747323737212514981008953608405403554297449754657277121730698907437007287563918954095) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((68129563583 : Int) * 1099511627776 - (136259127165 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G025082F00AtanUp - q11EdgeS003G025082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((60518887355097142657417568518597507980161303904783621816923793825438383390747323737212514981008953608405403554297449754657277121730698907437007287563918954095 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 520 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (60518887355543552700112755407685076384021726686505671351324884700011242835973751895863741464686157381143482906173305005807638268804747967959145512362718449263 : Int) * ((143 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanH0) + ((q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G025082F00AtanUp - q11EdgeS003G025082F00AtanDown)) = N3.frac (60518887355543552700112755407685076384021726686505671351324884700011242835973751895863741464686157381143482906173305005807638268804747967959145512362718449263) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G025082F00AtanSeries.lo = N3.frac (60518887354974349118679868837317430461625778937045263860518520634516736431203913611195784504658226846133723073122223303905418213475940258549497411970657235345) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2957cf7481fb736
  have hBridge52 : q11EdgeS003G025082F00AtanSeries.hi = N3.frac (60518887355543552700112755407685076384021726686505671351324884700011242835973751895863741464686157381143482906173305005807638268804747967959145512362718449263) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_996aa759557d057f
  have hInt53 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (60518887354974349118679868837317430461625778937045263860518520634516736431203913611195784504658226846133723073122223303905418213475940258549497411970657235345 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (60518887354974349118679868837317430461625778937045263860518520634516736431203913611195784504658226846133723073122223303905418213475940258549497411970657235345 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanH0) - ((q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanP6) / (13 : Rat))) = q11EdgeS003G025082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (60518887355543552700112755407685076384021726686505671351324884700011242835973751895863741464686157381143482906173305005807638268804747967959145512362718449263 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (60518887355543552700112755407685076384021726686505671351324884700011242835973751895863741464686157381143482906173305005807638268804747967959145512362718449263 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanH0) + ((q11EdgeS003G025082F00AtanDown * q11EdgeS003G025082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G025082F00AtanUp - q11EdgeS003G025082F00AtanDown)) = q11EdgeS003G025082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_db40c72824c41a73 : q11EdgeS003G025082F00AtanShifted.lo = N3.frac (60518887354974349118679868837317430461625778937045263860518520634516736431203913611195784504658226846133723073122223303905418213475940258549497411970657235345) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a90e8591611d336 : q11EdgeS003G025082F00AtanShifted.hi = N3.frac (60518887355543552700112755407685076384021726686505671351324884700011242835973751895863741464686157381143482906173305005807638268804747967959145512362718449263) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F00AtanShifted_exact : atanS q11EdgeS003G025082F00AtanReduced = q11EdgeS003G025082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G025082F00AtanReduced q11EdgeS003G025082F00AtanRatio q11EdgeS003G025082F00AtanIndex q11EdgeS003G025082F00AtanSeries q11EdgeS003G025082F00AtanShifted
    q11EdgeS003G025082F00AtanIndex_exact q11EdgeS003G025082F00AtanRatio_exact q11EdgeS003G025082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F00AtanSeries.lo = N3.frac (60518887354974349118679868837317430461625778937045263860518520634516736431203913611195784504658226846133723073122223303905418213475940258549497411970657235345) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2957cf7481fb736
  have hBridge5 : q11EdgeS003G025082F00AtanSeries.hi = N3.frac (60518887355543552700112755407685076384021726686505671351324884700011242835973751895863741464686157381143482906173305005807638268804747967959145512362718449263) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_996aa759557d057f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt8 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt9 : ((0 : Int) * ((143 * 2 ^ 520 : Nat) : Int) + (60518887354974349118679868837317430461625778937045263860518520634516736431203913611195784504658226846133723073122223303905418213475940258549497411970657235345 : Int) * 1) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (60518887354974349118679868837317430461625778937045263860518520634516736431203913611195784504658226846133723073122223303905418213475940258549497411970657235345 : Int) * 1 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G025082F00AtanSeries.lo) = N3.frac (60518887354974349118679868837317430461625778937045263860518520634516736431203913611195784504658226846133723073122223303905418213475940258549497411970657235345) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt13 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt14 : ((0 : Int) * ((143 * 2 ^ 520 : Nat) : Int) + (60518887355543552700112755407685076384021726686505671351324884700011242835973751895863741464686157381143482906173305005807638268804747967959145512362718449263 : Int) * 1) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (60518887355543552700112755407685076384021726686505671351324884700011242835973751895863741464686157381143482906173305005807638268804747967959145512362718449263 : Int) * 1 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G025082F00AtanSeries.hi) = N3.frac (60518887355543552700112755407685076384021726686505671351324884700011242835973751895863741464686157381143482906173305005807638268804747967959145512362718449263) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G025082F00AtanShifted.lo = N3.frac (60518887354974349118679868837317430461625778937045263860518520634516736431203913611195784504658226846133723073122223303905418213475940258549497411970657235345) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db40c72824c41a73
  have hBridge17 : q11EdgeS003G025082F00AtanShifted.hi = N3.frac (60518887355543552700112755407685076384021726686505671351324884700011242835973751895863741464686157381143482906173305005807638268804747967959145512362718449263) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a90e8591611d336
  have hInt18 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt19 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt20 : (60518887354974349118679868837317430461625778937045263860518520634516736431203913611195784504658226846133723073122223303905418213475940258549497411970657235345 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (60518887354974349118679868837317430461625778937045263860518520634516736431203913611195784504658226846133723073122223303905418213475940258549497411970657235345 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G025082F00AtanSeries.lo) = q11EdgeS003G025082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt23 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt24 : (60518887355543552700112755407685076384021726686505671351324884700011242835973751895863741464686157381143482906173305005807638268804747967959145512362718449263 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (60518887355543552700112755407685076384021726686505671351324884700011242835973751895863741464686157381143482906173305005807638268804747967959145512362718449263 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G025082F00AtanSeries.hi) = q11EdgeS003G025082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G025082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2c75446158f2260c : q11EdgeS003G025082F00AtanPositive.lo = N3.frac (67756637332742394701003373635278453967008295669787437725966333579783097693225934877444112063446478228997348385623343630113631670399482608016744223600183252360069466221687489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b3d5b81544aa312e : q11EdgeS003G025082F00AtanPositive.hi = N3.frac (67756637332796678184879320799228834186992538803821785790959256094249930625567353999312893024301255810559731551420343724079791823469099127578313362232190843043147775768546623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F00AtanPositive_exact : atanP q11EdgeS003G025082F00AtanMagnitude = q11EdgeS003G025082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G025082F00AtanMagnitude q11EdgeS003G025082F00AtanReduced q11EdgeS003G025082F00AtanShifted q11EdgeS003G025082F00AtanPositive
    q11EdgeS003G025082F00AtanReduced_exact q11EdgeS003G025082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F00AtanMagnitude = N3.frac (14575527018698746318461) (1806300669650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt7 : (1 : Int) * 1806300669650000000000 < (14575527018698746318461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12769226349048746318460 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G025082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G025082F00AtanShifted.lo = N3.frac (60518887354974349118679868837317430461625778937045263860518520634516736431203913611195784504658226846133723073122223303905418213475940258549497411970657235345) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db40c72824c41a73
  have hBridge24 : q11EdgeS003G025082F00AtanShifted.hi = N3.frac (60518887355543552700112755407685076384021726686505671351324884700011242835973751895863741464686157381143482906173305005807638268804747967959145512362718449263) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a90e8591611d336
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((143 * 2 ^ 520 : Nat) : Int) - (60518887355543552700112755407685076384021726686505671351324884700011242835973751895863741464686157381143482906173305005807638268804747967959145512362718449263 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (67756637332742394701003373635278453967008295669787437725966333579783097693225934877444112063446478228997348385623343630113631670399482608016744223600183252360069466221687489 : Int) * 100000000000000000000 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082F00AtanShifted.hi) = N3.frac (67756637332742394701003373635278453967008295669787437725966333579783097693225934877444112063446478228997348385623343630113631670399482608016744223600183252360069466221687489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((143 * 2 ^ 520 : Nat) : Int) - (60518887354974349118679868837317430461625778937045263860518520634516736431203913611195784504658226846133723073122223303905418213475940258549497411970657235345 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (67756637332796678184879320799228834186992538803821785790959256094249930625567353999312893024301255810559731551420343724079791823469099127578313362232190843043147775768546623 : Int) * 200000000000000000000 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082F00AtanShifted.lo) = N3.frac (67756637332796678184879320799228834186992538803821785790959256094249930625567353999312893024301255810559731551420343724079791823469099127578313362232190843043147775768546623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G025082F00AtanPositive.lo = N3.frac (67756637332742394701003373635278453967008295669787437725966333579783097693225934877444112063446478228997348385623343630113631670399482608016744223600183252360069466221687489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c75446158f2260c
  have hBridge46 : q11EdgeS003G025082F00AtanPositive.hi = N3.frac (67756637332796678184879320799228834186992538803821785790959256094249930625567353999312893024301255810559731551420343724079791823469099127578313362232190843043147775768546623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3d5b81544aa312e
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (67756637332742394701003373635278453967008295669787437725966333579783097693225934877444112063446478228997348385623343630113631670399482608016744223600183252360069466221687489 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (67756637332742394701003373635278453967008295669787437725966333579783097693225934877444112063446478228997348385623343630113631670399482608016744223600183252360069466221687489 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082F00AtanShifted.hi) = q11EdgeS003G025082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (67756637332796678184879320799228834186992538803821785790959256094249930625567353999312893024301255810559731551420343724079791823469099127578313362232190843043147775768546623 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (67756637332796678184879320799228834186992538803821785790959256094249930625567353999312893024301255810559731551420343724079791823469099127578313362232190843043147775768546623 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082F00AtanShifted.lo) = q11EdgeS003G025082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G025082F00AtanValue_exact : atanI q11EdgeS003G025082F00AtanArgument = q11EdgeS003G025082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G025082F00AtanArgument q11EdgeS003G025082F00AtanMagnitude q11EdgeS003G025082F00AtanPositive q11EdgeS003G025082F00AtanValue
    q11EdgeS003G025082F00AtanMagnitude_exact q11EdgeS003G025082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F00AtanArgument = N3.frac (14575527018698746318461) (1806300669650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt7 : (0 : Int) * 1806300669650000000000 ≤ (14575527018698746318461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14575527018698746318461 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G025082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082F00AtanPositive.lo = N3.frac (67756637332742394701003373635278453967008295669787437725966333579783097693225934877444112063446478228997348385623343630113631670399482608016744223600183252360069466221687489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c75446158f2260c
  have hBridge10 : q11EdgeS003G025082F00AtanPositive.hi = N3.frac (67756637332796678184879320799228834186992538803821785790959256094249930625567353999312893024301255810559731551420343724079791823469099127578313362232190843043147775768546623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3d5b81544aa312e
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1591540891841 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (67756637332742394701003373635278453967008295669787437725966333579783097693225934877444112063446478228997348385623343630113631670399482608016744223600183252360069466221687489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31484950179392195526368707359236858560049859888766056748700418968895241627951524557813120349274172562080844945293833542411048062001042868254006677772383669843059503964094464 rfl
  have hInt13 : (67756637332742394701003373635278453967008295669787437725966333579783097693225934877444112063446478228997348385623343630113631670399482608016744223600183252360069466221687489 : Int) * 1099511627776 < ((1591540891841 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15324535513522633214819905305397809316648121369649769740910647594879471660635321577017641970986256885176834637730275473020758706605118252408591266755693130156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS003G025082F00AtanPositive.lo) = N3.frac (1591540891841) 1099511627776 := root129_rdn_cert (1591540891841 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1591540891843 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (67756637332796678184879320799228834186992538803821785790959256094249930625567353999312893024301255810559731551420343724079791823469099127578313362232190843043147775768546623 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 44360786204272282674033396863590324056809665465674306059955738607277542011160551769216193079102263030102827056627430288862623764635511217636280619983670738188546876477800447 rfl
  have hInt17 : (67756637332796678184879320799228834186992538803821785790959256094249930625567353999312893024301255810559731551420343724079791823469099127578313362232190843043147775768546623 : Int) * 1099511627776 ≤ (1591540891843 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2448699488642546067155215801044343819888315792741520429655327956497171277426294365614569241158166417154852526396678726569183003970649903026317324544406061811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS003G025082F00AtanPositive.hi) = N3.frac (1591540891843) 1099511627776 := root129_rup_cert (1591540891843 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G025082F00AtanValue.lo = N3.frac (1591540891841) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G025082F00AtanValue.hi = N3.frac (1591540891843) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1591540891841 : Int) * 1099511627776 = (1591540891841 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G025082F00AtanPositive.lo) = q11EdgeS003G025082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1591540891843 : Int) * 1099511627776 = (1591540891843 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G025082F00AtanPositive.hi) = q11EdgeS003G025082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G025082F00 : EV := ⟨⟨((11352735533 : Rat) / 17179869184), ((181643768529 : Rat) / 274877906944)⟩, ⟨((1157724592903 : Rat) / 1099511627776), ((144715574113 : Rat) / 137438953472)⟩, ⟨((1591540891841 : Rat) / 1099511627776), ((1591540891843 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G025082F00AtU_exact : edge q11EdgeS003G025082F00U q11EdgeS003G025082Y = q11EdgeS003G025082F00 := by
  refine q11Edge082_exact q11EdgeS003G025082F00U q11EdgeS003G025082Y q11EdgeS003G025082F00LogArgument q11EdgeS003G025082F00AtanArgument q11EdgeS003G025082F00LogValue q11EdgeS003G025082F00AtanValue q11EdgeS003G025082F00
    q11EdgeS003G025082F00LogArgument_exact q11EdgeS003G025082F00AtanArgument_exact q11EdgeS003G025082F00LogValue_exact q11EdgeS003G025082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F00U = N3.frac (14575527018698746318461) (5124434015719686445000) := rfl
  have hBridge5 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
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
  have hInt17 : 0 < (5124434015719686445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5124434015719686444999 rfl
  have hInt18 : (0 : Int) * 5124434015719686445000 ≤ (14575527018698746318461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14575527018698746318461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G025082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1024886803143937289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1024886803143937288 rfl
  have hInt22 : (0 : Int) * 1024886803143937289 ≤ (361260133930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361260133930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G025082F00LogValue.lo = N3.frac (1157724592903) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G025082F00LogValue.hi = N3.frac (144715574113) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1157724592903 : Int) * (1099511627776 : Int) = (1157724592903 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F00LogValue.lo) = N3.frac (1157724592903) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (144715574113 : Int) * (137438953472 : Int) = (144715574113 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F00LogValue.hi) = N3.frac (144715574113) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G025082F00AtanValue.lo = N3.frac (1591540891841) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G025082F00AtanValue.hi = N3.frac (1591540891843) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1157724592903 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (58212965127 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F00LogValue.lo) - (1 : Rat)) = N3.frac (58212965127) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5634374786054656815270272696320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14575527018698746318461 : Int) * (58212965127 : Int) * (5634374786054656815270272696320000 : Int) = (848484646047156396355189829309547 : Int) * 5124434015719686445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F00LogValue.lo) - (1 : Rat))) = N3.frac (848484646047156396355189829309547) (5634374786054656815270272696320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (361260133930000000 : Int) * (1591540891841 : Int) * (8803710603210401273859801088 : Int) = (4491877154230869564571328125 : Int) * 1024886803143937289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G025082Y * q11EdgeS003G025082F00AtanValue.lo) = N3.frac (4491877154230869564571328125) (8803710603210401273859801088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5634374786054656815270272696320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5634374786054656815270272696320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((848484646047156396355189829309547 : Int) * 8803710603210401273859801088 + (4491877154230869564571328125 : Int) * 5634374786054656815270272696320000) * (5634374786054656815270272696320000 : Int) = (3723286024754912917680839829309547 : Int) * 5634374786054656815270272696320000 * 8803710603210401273859801088 := rfl
  have hBridge57 : ((q11EdgeS003G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F00AtanValue.lo)) = N3.frac (3723286024754912917680839829309547) (5634374786054656815270272696320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((144715574113 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (7276620641 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F00LogValue.hi) - (1 : Rat)) = N3.frac (7276620641) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (704296848256832101908784087040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14575527018698746318461 : Int) * (7276620641 : Int) * (704296848256832101908784087040000 : Int) = (106060580757716490421736071953501 : Int) * 5124434015719686445000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS003G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F00LogValue.hi) - (1 : Rat))) = N3.frac (106060580757716490421736071953501) (704296848256832101908784087040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (361260133930000000 : Int) * (1591540891843 : Int) * (8803710603210401273859801088 : Int) = (4491877154236514254163984375 : Int) * 1024886803143937289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G025082Y * q11EdgeS003G025082F00AtanValue.hi) = N3.frac (4491877154236514254163984375) (8803710603210401273859801088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (704296848256832101908784087040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (704296848256832101908784087040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((106060580757716490421736071953501 : Int) * 8803710603210401273859801088 + (4491877154236514254163984375 : Int) * 704296848256832101908784087040000) * (704296848256832101908784087040000 : Int) = (465410753096637630754854821953501 : Int) * 704296848256832101908784087040000 * 8803710603210401273859801088 := rfl
  have hBridge77 : ((q11EdgeS003G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F00AtanValue.hi)) = N3.frac (465410753096637630754854821953501) (704296848256832101908784087040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5634374786054656815270272696320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (726575074112 : Int) * 5634374786054656815270272696320000 ≤ (3723286024754912917680839829309547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1460113934665413931719946479337472 rfl
  have hInt80 : (3723286024754912917680839829309547 : Int) * 1099511627776 < ((726575074112 : Int)+1) * 5634374786054656815270272696320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4174260851389242883550326216982527 rfl
  have hBridge81 : (rdn ((q11EdgeS003G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F00AtanValue.lo))) = N3.frac (726575074112) 1099511627776 := root129_rdn_cert (726575074112 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (704296848256832101908784087040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((726575074116 : Int)-1) * 704296848256832101908784087040000 < (465410753096637630754854821953501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 569381024200433890035933722443775 rfl
  have hInt84 : (465410753096637630754854821953501 : Int) * 1099511627776 ≤ (726575074116 : Int) * 704296848256832101908784087040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134915824056398211872850364596224 rfl
  have hBridge85 : (rup ((q11EdgeS003G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F00AtanValue.hi))) = N3.frac (726575074116) 1099511627776 := root129_rup_cert (726575074116 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G025082F00.g.lo = N3.frac (11352735533) (17179869184) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (726575074112 : Int) * 17179869184 = (11352735533 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F00AtanValue.lo))) = q11EdgeS003G025082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G025082F00.g.hi = N3.frac (181643768529) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (726575074116 : Int) * 274877906944 = (181643768529 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F00AtanValue.hi))) = q11EdgeS003G025082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G025082F00.l.lo = N3.frac (1157724592903) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1157724592903 : Int) * 1099511627776 = (1157724592903 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F00LogValue.lo) = q11EdgeS003G025082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G025082F00.l.hi = N3.frac (144715574113) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (144715574113 : Int) * 137438953472 = (144715574113 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F00LogValue.hi) = q11EdgeS003G025082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G025082F00.a.lo = N3.frac (1591540891841) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1591540891841 : Int) * 1099511627776 = (1591540891841 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G025082F00AtanValue.lo = q11EdgeS003G025082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G025082F00.a.hi = N3.frac (1591540891843) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1591540891843 : Int) * 1099511627776 = (1591540891843 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G025082F00AtanValue.hi = q11EdgeS003G025082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G025082F00_exact : edge (q11EdgeS003G025082X + frequencyEdge 0) q11EdgeS003G025082Y = q11EdgeS003G025082F00 := by
  rw [q11EdgeS003G025082F00U_exact]
  exact q11EdgeS003G025082F00AtU_exact

end Li2Lean.P0.Q11Data
end
