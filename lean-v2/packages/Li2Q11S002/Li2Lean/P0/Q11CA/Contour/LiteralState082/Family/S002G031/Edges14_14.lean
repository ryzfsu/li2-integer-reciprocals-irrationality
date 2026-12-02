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
def q11EdgeS002G031082E0U : Rat := ((19242368984993591369 : Rat) / 8058795039989405000)
def q11EdgeS002G031082E0LogArgument : Rat := ((372735380708310805824218622000551294161 : Rat) / 64944177496557835733102512254025000000)
def q11EdgeS002G031082E0AtanArgument : Rat := ((19242368984993591369 : Rat) / 1570546578000000000)
theorem q11EdgeS002G031082E0U_exact : q11EdgeS002G031082X = q11EdgeS002G031082E0U := by
  have hBridge1 : q11EdgeS002G031082X = N3.frac (19242368984993591369) (8058795039989405000) := rfl
  have hBridge2 : q11EdgeS002G031082E0U = N3.frac (19242368984993591369) (8058795039989405000) := rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19242368984993591369 : Int) * 8058795039989405000 = (19242368984993591369 : Int) * 8058795039989405000 := rfl
  have hBridge6 : q11EdgeS002G031082X = q11EdgeS002G031082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G031082E0LogArgument_exact : q11EdgeS002G031082E0U ^ 2 + q11EdgeS002G031082Y ^ 2 = q11EdgeS002G031082E0LogArgument := by
  have hBridge1 : q11EdgeS002G031082E0U = N3.frac (19242368984993591369) (8058795039989405000) := rfl
  have hInt2 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19242368984993591369 : Int) * (19242368984993591369 : Int) * (64944177496557835733102512254025000000 : Int) = (370268764154643295740218622000551294161 : Int) * 8058795039989405000 * 8058795039989405000 := rfl
  have hBridge6 : (q11EdgeS002G031082E0U * q11EdgeS002G031082E0U) = N3.frac (370268764154643295740218622000551294161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E0U ^ 2) = (q11EdgeS002G031082E0U * q11EdgeS002G031082E0U) := pow_two q11EdgeS002G031082E0U
  have hBridge8 : (q11EdgeS002G031082E0U ^ 2) = N3.frac (370268764154643295740218622000551294161) (64944177496557835733102512254025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((370268764154643295740218622000551294161 : Int) * 2597767099862313429324100490161 + (98664662146700403360000000000 : Int) * 64944177496557835733102512254025000000) * (64944177496557835733102512254025000000 : Int) = (372735380708310805824218622000551294161 : Int) * 64944177496557835733102512254025000000 * 2597767099862313429324100490161 := rfl
  have hBridge21 : ((q11EdgeS002G031082E0U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = N3.frac (372735380708310805824218622000551294161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G031082E0LogArgument = N3.frac (372735380708310805824218622000551294161) (64944177496557835733102512254025000000) := rfl
  have hInt23 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (372735380708310805824218622000551294161 : Int) * 64944177496557835733102512254025000000 = (372735380708310805824218622000551294161 : Int) * 64944177496557835733102512254025000000 := rfl
  have hBridge26 : ((q11EdgeS002G031082E0U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = q11EdgeS002G031082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G031082E0AtanArgument_exact : q11EdgeS002G031082E0U / q11EdgeS002G031082Y = q11EdgeS002G031082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G031082E0U = N3.frac (19242368984993591369) (8058795039989405000) := rfl
  have hBridge2 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (314109315600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19242368984993591369 : Int) * 1611759007997881 * (1570546578000000000 : Int) = (19242368984993591369 : Int) * 8058795039989405000 * (314109315600000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G031082E0U / q11EdgeS002G031082Y) = N3.frac (19242368984993591369) (1570546578000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G031082E0AtanArgument = N3.frac (19242368984993591369) (1570546578000000000) := rfl
  have hInt10 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19242368984993591369 : Int) * 1570546578000000000 = (19242368984993591369 : Int) * 1570546578000000000 := rfl
  have hBridge13 : (q11EdgeS002G031082E0U / q11EdgeS002G031082Y) = q11EdgeS002G031082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G031082E0LogK : Int := 3
def q11EdgeS002G031082E0LogDown : Rat := ((788806058083 : Rat) / 1099511627776)
def q11EdgeS002G031082E0LogUp : Rat := ((197201514521 : Rat) / 274877906944)
def q11EdgeS002G031082E0LogY : Rat := ((-310705569693 : Rat) / 1888317685859)
theorem q11EdgeS002G031082E0LogK_exact : logRed q11EdgeS002G031082E0LogArgument = q11EdgeS002G031082E0LogK := by
  have hBridge1 : q11EdgeS002G031082E0LogArgument = N3.frac (372735380708310805824218622000551294161) (64944177496557835733102512254025000000) := rfl
  have hInt2 : (64944177496557835733102512254025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5834050514771718870795854301339724559 : Int) * 372735380708310805824218622000551294161 + (33483479559198496351216132105860066429 : Int) * 64944177496557835733102512254025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G031082E0LogArgument.num = (372735380708310805824218622000551294161 : Int) ∧ q11EdgeS002G031082E0LogArgument.den = (64944177496557835733102512254025000000 : Nat) := N3.canonical hInt2 (-5834050514771718870795854301339724559) (33483479559198496351216132105860066429) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 372735380708310805824218622000551294161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (372735380708310805824218622000551294161 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 372735380708310805824218622000551294161 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64944177496557835733102512254025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64944177496557835733102512254025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64944177496557835733102512254025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (519553419972462685864820098032200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (372735380708310805824218622000551294161 : Int) * 1 * (519553419972462685864820098032200000000 : Int) = (372735380708310805824218622000551294161 : Int) * 64944177496557835733102512254025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G031082E0LogArgument / pow2z (3 : Int)) = N3.frac (372735380708310805824218622000551294161) (519553419972462685864820098032200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (519553419972462685864820098032200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 519553419972462685864820098032199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (372735380708310805824218622000551294161 : Int) * 3 ≤ (4 : Int) * 519553419972462685864820098032200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 960007537764918325986624526127146117517 rfl
  have hBridge42 : (q11EdgeS002G031082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (519553419972462685864820098032200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 519553419972462685864820098032199999999 rfl
  have hInt45 : (2 : Int) * 519553419972462685864820098032200000000 ≤ (372735380708310805824218622000551294161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79099302180007045743015669937253882483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G031082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 125 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G031082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G031082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 372735380708310805824218622000551294161 : Int) - (Nat.log2 64944177496557835733102512254025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G031082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G031082E0LogDown_exact : rdn (q11EdgeS002G031082E0LogArgument / pow2z q11EdgeS002G031082E0LogK) = q11EdgeS002G031082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G031082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G031082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082E0LogArgument = N3.frac (372735380708310805824218622000551294161) (64944177496557835733102512254025000000) := rfl
  have hInt10 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (519553419972462685864820098032200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (372735380708310805824218622000551294161 : Int) * 1 * (519553419972462685864820098032200000000 : Int) = (372735380708310805824218622000551294161 : Int) * 64944177496557835733102512254025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082E0LogArgument / pow2z q11EdgeS002G031082E0LogK) = N3.frac (372735380708310805824218622000551294161) (519553419972462685864820098032200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (519553419972462685864820098032200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (788806058083 : Int) * 519553419972462685864820098032200000000 ≤ (372735380708310805824218622000551294161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 282188316281413064384491808071914215936 rfl
  have hInt18 : (372735380708310805824218622000551294161 : Int) * 1099511627776 < ((788806058083 : Int)+1) * 519553419972462685864820098032200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237365103691049621480328289960285784063 rfl
  have hBridge19 : (rdn (q11EdgeS002G031082E0LogArgument / pow2z q11EdgeS002G031082E0LogK)) = N3.frac (788806058083) 1099511627776 := root129_rdn_cert (788806058083 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082E0LogDown = N3.frac (788806058083) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (788806058083 : Int) * 1099511627776 = (788806058083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G031082E0LogArgument / pow2z q11EdgeS002G031082E0LogK)) = q11EdgeS002G031082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082E0LogUp_exact : rup (q11EdgeS002G031082E0LogArgument / pow2z q11EdgeS002G031082E0LogK) = q11EdgeS002G031082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G031082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G031082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082E0LogArgument = N3.frac (372735380708310805824218622000551294161) (64944177496557835733102512254025000000) := rfl
  have hInt10 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (519553419972462685864820098032200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (372735380708310805824218622000551294161 : Int) * 1 * (519553419972462685864820098032200000000 : Int) = (372735380708310805824218622000551294161 : Int) * 64944177496557835733102512254025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082E0LogArgument / pow2z q11EdgeS002G031082E0LogK) = N3.frac (372735380708310805824218622000551294161) (519553419972462685864820098032200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (519553419972462685864820098032200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((788806058084 : Int)-1) * 519553419972462685864820098032200000000 < (372735380708310805824218622000551294161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282188316281413064384491808071914215935 rfl
  have hInt18 : (372735380708310805824218622000551294161 : Int) * 1099511627776 ≤ (788806058084 : Int) * 519553419972462685864820098032200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 237365103691049621480328289960285784064 rfl
  have hBridge19 : (rup (q11EdgeS002G031082E0LogArgument / pow2z q11EdgeS002G031082E0LogK)) = N3.frac (788806058084) 1099511627776 := root129_rup_cert (788806058084 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082E0LogUp = N3.frac (197201514521) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (788806058084 : Int) * 274877906944 = (197201514521 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G031082E0LogArgument / pow2z q11EdgeS002G031082E0LogK)) = q11EdgeS002G031082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082E0LogY_exact : logCoordinate q11EdgeS002G031082E0LogDown = q11EdgeS002G031082E0LogY := by
  have hBridge1 : q11EdgeS002G031082E0LogDown = N3.frac (788806058083) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((788806058083 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-310705569693 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G031082E0LogDown - (1 : Rat)) = N3.frac (-310705569693) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((788806058083 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1888317685859 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G031082E0LogDown + (1 : Rat)) = N3.frac (1888317685859) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-310705569693 : Int) * 1099511627776 * (1888317685859 : Int) = (-310705569693 : Int) * 1099511627776 * (1888317685859 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G031082E0LogDown - (1 : Rat)) / (q11EdgeS002G031082E0LogDown + (1 : Rat))) = N3.frac (-310705569693) (1888317685859) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G031082E0LogDown = ((q11EdgeS002G031082E0LogDown - (1 : Rat)) / (q11EdgeS002G031082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G031082E0LogDown = N3.frac (-310705569693) (1888317685859) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G031082E0LogY = N3.frac (-310705569693) (1888317685859) := rfl
  have hInt23 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-310705569693 : Int) * 1888317685859 = (-310705569693 : Int) * 1888317685859 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G031082E0LogDown = q11EdgeS002G031082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G031082E0LogH0 : Rat := ((223963589115396473390850433384316833636763591910673184261475451622079586282090231372687084005494406458495437077046644418977772 : Rat) / 221927610338211681500890589283957785388370147467992860345035195830184558336569116099555560176478520953219417730325028559809385)
def q11EdgeS002G031082E0LogH1 : Rat := ((63269794581969113127704619032539848682914188111627432262786761239442157093272845234802440054762913089 : Rat) / 186716402034061355659365357705017991621991095534166285994311167694322325902008007272178884043655238755)
def q11EdgeS002G031082E0LogH2 : Rat := ((3559891534401656348266718455213831778232129348241257177984662816422039444832 : Rat) / 17454647954506396147615207771518753631518547591249761118963801842236493653785)
def q11EdgeS002G031082E0LogH3 : Rat := ((142870120525039956571352455742194580896987648680935 : Rat) / 979018656840366326147513819234320488966647031922397)
def q11EdgeS002G031082E0LogH4 : Rat := ((40092022069351044215274932 : Rat) / 353008624590061011848220219)
def q11EdgeS002G031082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082E0LogP1 : Rat := ((96537951038251680114249 : Rat) / 3565743682727889008567881)
def q11EdgeS002G031082E0LogP2 : Rat := ((9319575990663878642537279759160832389692834001 : Rat) / 12714528010913848391526153496549616739826584830161)
def q11EdgeS002G031082E0LogP3 : Rat := ((899692770683975413458520339813688122804518618148203475189388271780249 : Rat) / 45336747933782847136662877328620139302645578159090288620685199590224658841)
def q11EdgeS002G031082E0LogP4 : Rat := ((86854496645758615014969185098793693452851548934072180903603600213742879134602535730941668001 : Rat) / 161659222540312862042740569441574018720338610852092022505897114886859156625115157811410289215285921)
def q11EdgeS002G031082E0LogP5 : Rat := ((8384755144640239956320630743654348222765442817600215651160526855853467950775013934624799251556557838764846307446249 : Rat) / 576435351527822549352962569568721520489273110306474961935156352805674177497582119739105351107736418060310175922922152103401)
def q11EdgeS002G031082E0LogP6 : Rat := ((809447081621008369160605255472390549040371303876349619941038928231757292062940722942830518462506962419076275391786593818459459727746502001 : Rat) / 2055420713211363259099524194131684590275676574194246003890497797872765697989868732353452423171741878584726553117273105789893419231536621974839463281)
theorem q11EdgeS002G031082E0LogH6_exact : hsum (q11EdgeS002G031082E0LogY ^ 2) 6 0 = q11EdgeS002G031082E0LogH6 := by
  have hBridge1 : q11EdgeS002G031082E0LogY = N3.frac (-310705569693) (1888317685859) := rfl
  have hInt2 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310705569693 : Int) * (-310705569693 : Int) * (3565743682727889008567881 : Int) = (96537951038251680114249 : Int) * 1888317685859 * 1888317685859 := rfl
  have hBridge6 : (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) = N3.frac (96537951038251680114249) (3565743682727889008567881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E0LogY ^ 2) = (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) := pow_two q11EdgeS002G031082E0LogY
  have hBridge8 : (q11EdgeS002G031082E0LogY ^ 2) = N3.frac (96537951038251680114249) (3565743682727889008567881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G031082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G031082E0LogH5_exact : hsum (q11EdgeS002G031082E0LogY ^ 2) 5 1 = q11EdgeS002G031082E0LogH5 := by
  have hBridge1 : q11EdgeS002G031082E0LogY = N3.frac (-310705569693) (1888317685859) := rfl
  have hInt2 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310705569693 : Int) * (-310705569693 : Int) * (3565743682727889008567881 : Int) = (96537951038251680114249 : Int) * 1888317685859 * 1888317685859 := rfl
  have hBridge6 : (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) = N3.frac (96537951038251680114249) (3565743682727889008567881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E0LogY ^ 2) = (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) := pow_two q11EdgeS002G031082E0LogY
  have hBridge8 : (q11EdgeS002G031082E0LogY ^ 2) = N3.frac (96537951038251680114249) (3565743682727889008567881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96537951038251680114249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3565743682727889008567881 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G031082E0LogY ^ 2) * q11EdgeS002G031082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082E0LogY ^ 2) * q11EdgeS002G031082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082E0LogY ^ 2) * q11EdgeS002G031082E0LogH6)) = q11EdgeS002G031082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082E0LogY ^ 2) 5 0 q11EdgeS002G031082E0LogH6 q11EdgeS002G031082E0LogH5 q11EdgeS002G031082E0LogH6_exact hBridge32
theorem q11EdgeS002G031082E0LogH4_exact : hsum (q11EdgeS002G031082E0LogY ^ 2) 4 2 = q11EdgeS002G031082E0LogH4 := by
  have hBridge1 : q11EdgeS002G031082E0LogY = N3.frac (-310705569693) (1888317685859) := rfl
  have hInt2 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310705569693 : Int) * (-310705569693 : Int) * (3565743682727889008567881 : Int) = (96537951038251680114249 : Int) * 1888317685859 * 1888317685859 := rfl
  have hBridge6 : (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) = N3.frac (96537951038251680114249) (3565743682727889008567881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E0LogY ^ 2) = (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) := pow_two q11EdgeS002G031082E0LogY
  have hBridge8 : (q11EdgeS002G031082E0LogY ^ 2) = N3.frac (96537951038251680114249) (3565743682727889008567881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082E0LogH4 = N3.frac (40092022069351044215274932) (353008624590061011848220219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39223180510006779094246691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96537951038251680114249 : Int) * (1 : Int) * (39223180510006779094246691 : Int) = (96537951038251680114249 : Int) * 3565743682727889008567881 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G031082E0LogY ^ 2) * q11EdgeS002G031082E0LogH5) = N3.frac (96537951038251680114249) (39223180510006779094246691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39223180510006779094246691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353008624590061011848220219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39223180510006779094246691 + (96537951038251680114249 : Int) * 9) * (353008624590061011848220219 : Int) = (40092022069351044215274932 : Int) * 9 * 39223180510006779094246691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082E0LogY ^ 2) * q11EdgeS002G031082E0LogH5)) = N3.frac (40092022069351044215274932) (353008624590061011848220219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353008624590061011848220219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353008624590061011848220219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40092022069351044215274932 : Int) * 353008624590061011848220219 = (40092022069351044215274932 : Int) * 353008624590061011848220219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082E0LogY ^ 2) * q11EdgeS002G031082E0LogH5)) = q11EdgeS002G031082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082E0LogY ^ 2) 4 1 q11EdgeS002G031082E0LogH5 q11EdgeS002G031082E0LogH4 q11EdgeS002G031082E0LogH5_exact hBridge32
theorem q11EdgeS002G031082E0LogH3_exact : hsum (q11EdgeS002G031082E0LogY ^ 2) 3 3 = q11EdgeS002G031082E0LogH3 := by
  have hBridge1 : q11EdgeS002G031082E0LogY = N3.frac (-310705569693) (1888317685859) := rfl
  have hInt2 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310705569693 : Int) * (-310705569693 : Int) * (3565743682727889008567881 : Int) = (96537951038251680114249 : Int) * 1888317685859 * 1888317685859 := rfl
  have hBridge6 : (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) = N3.frac (96537951038251680114249) (3565743682727889008567881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E0LogY ^ 2) = (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) := pow_two q11EdgeS002G031082E0LogY
  have hBridge8 : (q11EdgeS002G031082E0LogY ^ 2) = N3.frac (96537951038251680114249) (3565743682727889008567881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082E0LogH3 = N3.frac (142870120525039956571352455742194580896987648680935) (979018656840366326147513819234320488966647031922397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082E0LogH4 = N3.frac (40092022069351044215274932) (353008624590061011848220219) := rfl
  have hInt19 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353008624590061011848220219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (139859808120052332306787688462045784138092433131771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96537951038251680114249 : Int) * (40092022069351044215274932 : Int) * (139859808120052332306787688462045784138092433131771 : Int) = (430044629283946323509252468592685251270745078452 : Int) * 3565743682727889008567881 * 353008624590061011848220219 := rfl
  have hBridge23 : ((q11EdgeS002G031082E0LogY ^ 2) * q11EdgeS002G031082E0LogH4) = N3.frac (430044629283946323509252468592685251270745078452) (139859808120052332306787688462045784138092433131771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139859808120052332306787688462045784138092433131771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (979018656840366326147513819234320488966647031922397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 139859808120052332306787688462045784138092433131771 + (430044629283946323509252468592685251270745078452 : Int) * 7) * (979018656840366326147513819234320488966647031922397 : Int) = (142870120525039956571352455742194580896987648680935 : Int) * 7 * 139859808120052332306787688462045784138092433131771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082E0LogY ^ 2) * q11EdgeS002G031082E0LogH4)) = N3.frac (142870120525039956571352455742194580896987648680935) (979018656840366326147513819234320488966647031922397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (979018656840366326147513819234320488966647031922397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (979018656840366326147513819234320488966647031922397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142870120525039956571352455742194580896987648680935 : Int) * 979018656840366326147513819234320488966647031922397 = (142870120525039956571352455742194580896987648680935 : Int) * 979018656840366326147513819234320488966647031922397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082E0LogY ^ 2) * q11EdgeS002G031082E0LogH4)) = q11EdgeS002G031082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082E0LogY ^ 2) 3 2 q11EdgeS002G031082E0LogH4 q11EdgeS002G031082E0LogH3 q11EdgeS002G031082E0LogH4_exact hBridge32
theorem q11EdgeS002G031082E0LogH2_exact : hsum (q11EdgeS002G031082E0LogY ^ 2) 2 4 = q11EdgeS002G031082E0LogH2 := by
  have hBridge1 : q11EdgeS002G031082E0LogY = N3.frac (-310705569693) (1888317685859) := rfl
  have hInt2 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310705569693 : Int) * (-310705569693 : Int) * (3565743682727889008567881 : Int) = (96537951038251680114249 : Int) * 1888317685859 * 1888317685859 := rfl
  have hBridge6 : (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) = N3.frac (96537951038251680114249) (3565743682727889008567881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E0LogY ^ 2) = (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) := pow_two q11EdgeS002G031082E0LogY
  have hBridge8 : (q11EdgeS002G031082E0LogY ^ 2) = N3.frac (96537951038251680114249) (3565743682727889008567881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082E0LogH2 = N3.frac (3559891534401656348266718455213831778232129348241257177984662816422039444832) (17454647954506396147615207771518753631518547591249761118963801842236493653785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082E0LogH3 = N3.frac (142870120525039956571352455742194580896987648680935) (979018656840366326147513819234320488966647031922397) := rfl
  have hInt19 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (979018656840366326147513819234320488966647031922397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3490929590901279229523041554303750726303709518249952223792760368447298730757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96537951038251680114249 : Int) * (142870120525039956571352455742194580896987648680935 : Int) * (3490929590901279229523041554303750726303709518249952223792760368447298730757 : Int) = (13792388700075423748735380182016210385683965998260990838380489594948142815 : Int) * 3565743682727889008567881 * 979018656840366326147513819234320488966647031922397 := rfl
  have hBridge23 : ((q11EdgeS002G031082E0LogY ^ 2) * q11EdgeS002G031082E0LogH3) = N3.frac (13792388700075423748735380182016210385683965998260990838380489594948142815) (3490929590901279229523041554303750726303709518249952223792760368447298730757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3490929590901279229523041554303750726303709518249952223792760368447298730757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17454647954506396147615207771518753631518547591249761118963801842236493653785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3490929590901279229523041554303750726303709518249952223792760368447298730757 + (13792388700075423748735380182016210385683965998260990838380489594948142815 : Int) * 5) * (17454647954506396147615207771518753631518547591249761118963801842236493653785 : Int) = (3559891534401656348266718455213831778232129348241257177984662816422039444832 : Int) * 5 * 3490929590901279229523041554303750726303709518249952223792760368447298730757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082E0LogY ^ 2) * q11EdgeS002G031082E0LogH3)) = N3.frac (3559891534401656348266718455213831778232129348241257177984662816422039444832) (17454647954506396147615207771518753631518547591249761118963801842236493653785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17454647954506396147615207771518753631518547591249761118963801842236493653785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17454647954506396147615207771518753631518547591249761118963801842236493653785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3559891534401656348266718455213831778232129348241257177984662816422039444832 : Int) * 17454647954506396147615207771518753631518547591249761118963801842236493653785 = (3559891534401656348266718455213831778232129348241257177984662816422039444832 : Int) * 17454647954506396147615207771518753631518547591249761118963801842236493653785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082E0LogY ^ 2) * q11EdgeS002G031082E0LogH3)) = q11EdgeS002G031082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082E0LogY ^ 2) 2 3 q11EdgeS002G031082E0LogH3 q11EdgeS002G031082E0LogH2 q11EdgeS002G031082E0LogH3_exact hBridge32
theorem q11EdgeS002G031082E0LogH1_exact : hsum (q11EdgeS002G031082E0LogY ^ 2) 1 5 = q11EdgeS002G031082E0LogH1 := by
  have hBridge1 : q11EdgeS002G031082E0LogY = N3.frac (-310705569693) (1888317685859) := rfl
  have hInt2 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310705569693 : Int) * (-310705569693 : Int) * (3565743682727889008567881 : Int) = (96537951038251680114249 : Int) * 1888317685859 * 1888317685859 := rfl
  have hBridge6 : (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) = N3.frac (96537951038251680114249) (3565743682727889008567881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E0LogY ^ 2) = (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) := pow_two q11EdgeS002G031082E0LogY
  have hBridge8 : (q11EdgeS002G031082E0LogY ^ 2) = N3.frac (96537951038251680114249) (3565743682727889008567881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082E0LogH1 = N3.frac (63269794581969113127704619032539848682914188111627432262786761239442157093272845234802440054762913089) (186716402034061355659365357705017991621991095534166285994311167694322325902008007272178884043655238755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082E0LogH2 = N3.frac (3559891534401656348266718455213831778232129348241257177984662816422039444832) (17454647954506396147615207771518753631518547591249761118963801842236493653785) := rfl
  have hInt19 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17454647954506396147615207771518753631518547591249761118963801842236493653785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62238800678020451886455119235005997207330365178055428664770389231440775300669335757392961347885079585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96537951038251680114249 : Int) * (3559891534401656348266718455213831778232129348241257177984662816422039444832 : Int) * (62238800678020451886455119235005997207330365178055428664770389231440775300669335757392961347885079585 : Int) = (343664634649553747083166599177950491861274311190667866005457336000460597534503159136492902292611168 : Int) * 3565743682727889008567881 * 17454647954506396147615207771518753631518547591249761118963801842236493653785 := rfl
  have hBridge23 : ((q11EdgeS002G031082E0LogY ^ 2) * q11EdgeS002G031082E0LogH2) = N3.frac (343664634649553747083166599177950491861274311190667866005457336000460597534503159136492902292611168) (62238800678020451886455119235005997207330365178055428664770389231440775300669335757392961347885079585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62238800678020451886455119235005997207330365178055428664770389231440775300669335757392961347885079585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (186716402034061355659365357705017991621991095534166285994311167694322325902008007272178884043655238755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62238800678020451886455119235005997207330365178055428664770389231440775300669335757392961347885079585 + (343664634649553747083166599177950491861274311190667866005457336000460597534503159136492902292611168 : Int) * 3) * (186716402034061355659365357705017991621991095534166285994311167694322325902008007272178884043655238755 : Int) = (63269794581969113127704619032539848682914188111627432262786761239442157093272845234802440054762913089 : Int) * 3 * 62238800678020451886455119235005997207330365178055428664770389231440775300669335757392961347885079585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082E0LogY ^ 2) * q11EdgeS002G031082E0LogH2)) = N3.frac (63269794581969113127704619032539848682914188111627432262786761239442157093272845234802440054762913089) (186716402034061355659365357705017991621991095534166285994311167694322325902008007272178884043655238755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (186716402034061355659365357705017991621991095534166285994311167694322325902008007272178884043655238755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (186716402034061355659365357705017991621991095534166285994311167694322325902008007272178884043655238755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63269794581969113127704619032539848682914188111627432262786761239442157093272845234802440054762913089 : Int) * 186716402034061355659365357705017991621991095534166285994311167694322325902008007272178884043655238755 = (63269794581969113127704619032539848682914188111627432262786761239442157093272845234802440054762913089 : Int) * 186716402034061355659365357705017991621991095534166285994311167694322325902008007272178884043655238755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082E0LogY ^ 2) * q11EdgeS002G031082E0LogH2)) = q11EdgeS002G031082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082E0LogY ^ 2) 1 4 q11EdgeS002G031082E0LogH2 q11EdgeS002G031082E0LogH1 q11EdgeS002G031082E0LogH2_exact hBridge32
theorem q11EdgeS002G031082E0LogH0_exact : hsum (q11EdgeS002G031082E0LogY ^ 2) 0 6 = q11EdgeS002G031082E0LogH0 := by
  have hBridge1 : q11EdgeS002G031082E0LogY = N3.frac (-310705569693) (1888317685859) := rfl
  have hInt2 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310705569693 : Int) * (-310705569693 : Int) * (3565743682727889008567881 : Int) = (96537951038251680114249 : Int) * 1888317685859 * 1888317685859 := rfl
  have hBridge6 : (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) = N3.frac (96537951038251680114249) (3565743682727889008567881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E0LogY ^ 2) = (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) := pow_two q11EdgeS002G031082E0LogY
  have hBridge8 : (q11EdgeS002G031082E0LogY ^ 2) = N3.frac (96537951038251680114249) (3565743682727889008567881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082E0LogH0 = N3.frac (223963589115396473390850433384316833636763591910673184261475451622079586282090231372687084005494406458495437077046644418977772) (221927610338211681500890589283957785388370147467992860345035195830184558336569116099555560176478520953219417730325028559809385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082E0LogH1 = N3.frac (63269794581969113127704619032539848682914188111627432262786761239442157093272845234802440054762913089) (186716402034061355659365357705017991621991095534166285994311167694322325902008007272178884043655238755) := rfl
  have hInt19 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (186716402034061355659365357705017991621991095534166285994311167694322325902008007272178884043655238755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221927610338211681500890589283957785388370147467992860345035195830184558336569116099555560176478520953219417730325028559809385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96537951038251680114249 : Int) * (63269794581969113127704619032539848682914188111627432262786761239442157093272845234802440054762913089 : Int) * (221927610338211681500890589283957785388370147467992860345035195830184558336569116099555560176478520953219417730325028559809385 : Int) = (2035978777184791889959844100359048248393444442680323916440255791895027945521115273131523829015885505276019346721615859168387 : Int) * 3565743682727889008567881 * 186716402034061355659365357705017991621991095534166285994311167694322325902008007272178884043655238755 := rfl
  have hBridge23 : ((q11EdgeS002G031082E0LogY ^ 2) * q11EdgeS002G031082E0LogH1) = N3.frac (2035978777184791889959844100359048248393444442680323916440255791895027945521115273131523829015885505276019346721615859168387) (221927610338211681500890589283957785388370147467992860345035195830184558336569116099555560176478520953219417730325028559809385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (221927610338211681500890589283957785388370147467992860345035195830184558336569116099555560176478520953219417730325028559809385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (221927610338211681500890589283957785388370147467992860345035195830184558336569116099555560176478520953219417730325028559809385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 221927610338211681500890589283957785388370147467992860345035195830184558336569116099555560176478520953219417730325028559809385 + (2035978777184791889959844100359048248393444442680323916440255791895027945521115273131523829015885505276019346721615859168387 : Int) * 1) * (221927610338211681500890589283957785388370147467992860345035195830184558336569116099555560176478520953219417730325028559809385 : Int) = (223963589115396473390850433384316833636763591910673184261475451622079586282090231372687084005494406458495437077046644418977772 : Int) * 1 * 221927610338211681500890589283957785388370147467992860345035195830184558336569116099555560176478520953219417730325028559809385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082E0LogY ^ 2) * q11EdgeS002G031082E0LogH1)) = N3.frac (223963589115396473390850433384316833636763591910673184261475451622079586282090231372687084005494406458495437077046644418977772) (221927610338211681500890589283957785388370147467992860345035195830184558336569116099555560176478520953219417730325028559809385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (221927610338211681500890589283957785388370147467992860345035195830184558336569116099555560176478520953219417730325028559809385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (221927610338211681500890589283957785388370147467992860345035195830184558336569116099555560176478520953219417730325028559809385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (223963589115396473390850433384316833636763591910673184261475451622079586282090231372687084005494406458495437077046644418977772 : Int) * 221927610338211681500890589283957785388370147467992860345035195830184558336569116099555560176478520953219417730325028559809385 = (223963589115396473390850433384316833636763591910673184261475451622079586282090231372687084005494406458495437077046644418977772 : Int) * 221927610338211681500890589283957785388370147467992860345035195830184558336569116099555560176478520953219417730325028559809385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082E0LogY ^ 2) * q11EdgeS002G031082E0LogH1)) = q11EdgeS002G031082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082E0LogY ^ 2) 0 5 q11EdgeS002G031082E0LogH1 q11EdgeS002G031082E0LogH0 q11EdgeS002G031082E0LogH1_exact hBridge32
theorem q11EdgeS002G031082E0LogP0_exact : (q11EdgeS002G031082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G031082E0LogP0 := by
  have hBridge1 : q11EdgeS002G031082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G031082E0LogP1_exact : (q11EdgeS002G031082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G031082E0LogP1 := by
  have hBridge1 : q11EdgeS002G031082E0LogP1 = N3.frac (96537951038251680114249) (3565743682727889008567881) := rfl
  have hBridge2 : q11EdgeS002G031082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082E0LogY = N3.frac (-310705569693) (1888317685859) := rfl
  have hInt4 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310705569693 : Int) * (-310705569693 : Int) * (3565743682727889008567881 : Int) = (96537951038251680114249 : Int) * 1888317685859 * 1888317685859 := rfl
  have hBridge8 : (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) = N3.frac (96537951038251680114249) (3565743682727889008567881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E0LogY ^ 2) = (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) := pow_two q11EdgeS002G031082E0LogY
  have hBridge10 : (q11EdgeS002G031082E0LogY ^ 2) = N3.frac (96537951038251680114249) (3565743682727889008567881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (96537951038251680114249 : Int) * (3565743682727889008567881 : Int) = (96537951038251680114249 : Int) * 1 * 3565743682727889008567881 := rfl
  have hBridge15 : (q11EdgeS002G031082E0LogP0 * (q11EdgeS002G031082E0LogY ^ 2)) = N3.frac (96537951038251680114249) (3565743682727889008567881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96537951038251680114249 : Int) * 3565743682727889008567881 = (96537951038251680114249 : Int) * 3565743682727889008567881 := rfl
  have hBridge19 : (q11EdgeS002G031082E0LogP0 * (q11EdgeS002G031082E0LogY ^ 2)) = q11EdgeS002G031082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E0LogY ^ 2) 0 q11EdgeS002G031082E0LogP0 q11EdgeS002G031082E0LogP1 q11EdgeS002G031082E0LogP0_exact hBridge19
theorem q11EdgeS002G031082E0LogP2_exact : (q11EdgeS002G031082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G031082E0LogP2 := by
  have hBridge1 : q11EdgeS002G031082E0LogP2 = N3.frac (9319575990663878642537279759160832389692834001) (12714528010913848391526153496549616739826584830161) := rfl
  have hBridge2 : q11EdgeS002G031082E0LogP1 = N3.frac (96537951038251680114249) (3565743682727889008567881) := rfl
  have hBridge3 : q11EdgeS002G031082E0LogY = N3.frac (-310705569693) (1888317685859) := rfl
  have hInt4 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310705569693 : Int) * (-310705569693 : Int) * (3565743682727889008567881 : Int) = (96537951038251680114249 : Int) * 1888317685859 * 1888317685859 := rfl
  have hBridge8 : (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) = N3.frac (96537951038251680114249) (3565743682727889008567881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E0LogY ^ 2) = (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) := pow_two q11EdgeS002G031082E0LogY
  have hBridge10 : (q11EdgeS002G031082E0LogY ^ 2) = N3.frac (96537951038251680114249) (3565743682727889008567881) := hBridge9.trans hBridge8
  have hInt11 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12714528010913848391526153496549616739826584830161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96537951038251680114249 : Int) * (96537951038251680114249 : Int) * (12714528010913848391526153496549616739826584830161 : Int) = (9319575990663878642537279759160832389692834001 : Int) * 3565743682727889008567881 * 3565743682727889008567881 := rfl
  have hBridge15 : (q11EdgeS002G031082E0LogP1 * (q11EdgeS002G031082E0LogY ^ 2)) = N3.frac (9319575990663878642537279759160832389692834001) (12714528010913848391526153496549616739826584830161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12714528010913848391526153496549616739826584830161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12714528010913848391526153496549616739826584830161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9319575990663878642537279759160832389692834001 : Int) * 12714528010913848391526153496549616739826584830161 = (9319575990663878642537279759160832389692834001 : Int) * 12714528010913848391526153496549616739826584830161 := rfl
  have hBridge19 : (q11EdgeS002G031082E0LogP1 * (q11EdgeS002G031082E0LogY ^ 2)) = q11EdgeS002G031082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E0LogY ^ 2) 1 q11EdgeS002G031082E0LogP1 q11EdgeS002G031082E0LogP2 q11EdgeS002G031082E0LogP1_exact hBridge19
theorem q11EdgeS002G031082E0LogP3_exact : (q11EdgeS002G031082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G031082E0LogP3 := by
  have hBridge1 : q11EdgeS002G031082E0LogP3 = N3.frac (899692770683975413458520339813688122804518618148203475189388271780249) (45336747933782847136662877328620139302645578159090288620685199590224658841) := rfl
  have hBridge2 : q11EdgeS002G031082E0LogP2 = N3.frac (9319575990663878642537279759160832389692834001) (12714528010913848391526153496549616739826584830161) := rfl
  have hBridge3 : q11EdgeS002G031082E0LogY = N3.frac (-310705569693) (1888317685859) := rfl
  have hInt4 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310705569693 : Int) * (-310705569693 : Int) * (3565743682727889008567881 : Int) = (96537951038251680114249 : Int) * 1888317685859 * 1888317685859 := rfl
  have hBridge8 : (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) = N3.frac (96537951038251680114249) (3565743682727889008567881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E0LogY ^ 2) = (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) := pow_two q11EdgeS002G031082E0LogY
  have hBridge10 : (q11EdgeS002G031082E0LogY ^ 2) = N3.frac (96537951038251680114249) (3565743682727889008567881) := hBridge9.trans hBridge8
  have hInt11 : (12714528010913848391526153496549616739826584830161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45336747933782847136662877328620139302645578159090288620685199590224658841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9319575990663878642537279759160832389692834001 : Int) * (96537951038251680114249 : Int) * (45336747933782847136662877328620139302645578159090288620685199590224658841 : Int) = (899692770683975413458520339813688122804518618148203475189388271780249 : Int) * 12714528010913848391526153496549616739826584830161 * 3565743682727889008567881 := rfl
  have hBridge15 : (q11EdgeS002G031082E0LogP2 * (q11EdgeS002G031082E0LogY ^ 2)) = N3.frac (899692770683975413458520339813688122804518618148203475189388271780249) (45336747933782847136662877328620139302645578159090288620685199590224658841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45336747933782847136662877328620139302645578159090288620685199590224658841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45336747933782847136662877328620139302645578159090288620685199590224658841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (899692770683975413458520339813688122804518618148203475189388271780249 : Int) * 45336747933782847136662877328620139302645578159090288620685199590224658841 = (899692770683975413458520339813688122804518618148203475189388271780249 : Int) * 45336747933782847136662877328620139302645578159090288620685199590224658841 := rfl
  have hBridge19 : (q11EdgeS002G031082E0LogP2 * (q11EdgeS002G031082E0LogY ^ 2)) = q11EdgeS002G031082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E0LogY ^ 2) 2 q11EdgeS002G031082E0LogP2 q11EdgeS002G031082E0LogP3 q11EdgeS002G031082E0LogP2_exact hBridge19
theorem q11EdgeS002G031082E0LogP4_exact : (q11EdgeS002G031082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G031082E0LogP4 := by
  have hBridge1 : q11EdgeS002G031082E0LogP4 = N3.frac (86854496645758615014969185098793693452851548934072180903603600213742879134602535730941668001) (161659222540312862042740569441574018720338610852092022505897114886859156625115157811410289215285921) := rfl
  have hBridge2 : q11EdgeS002G031082E0LogP3 = N3.frac (899692770683975413458520339813688122804518618148203475189388271780249) (45336747933782847136662877328620139302645578159090288620685199590224658841) := rfl
  have hBridge3 : q11EdgeS002G031082E0LogY = N3.frac (-310705569693) (1888317685859) := rfl
  have hInt4 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310705569693 : Int) * (-310705569693 : Int) * (3565743682727889008567881 : Int) = (96537951038251680114249 : Int) * 1888317685859 * 1888317685859 := rfl
  have hBridge8 : (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) = N3.frac (96537951038251680114249) (3565743682727889008567881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E0LogY ^ 2) = (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) := pow_two q11EdgeS002G031082E0LogY
  have hBridge10 : (q11EdgeS002G031082E0LogY ^ 2) = N3.frac (96537951038251680114249) (3565743682727889008567881) := hBridge9.trans hBridge8
  have hInt11 : (45336747933782847136662877328620139302645578159090288620685199590224658841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (161659222540312862042740569441574018720338610852092022505897114886859156625115157811410289215285921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (899692770683975413458520339813688122804518618148203475189388271780249 : Int) * (96537951038251680114249 : Int) * (161659222540312862042740569441574018720338610852092022505897114886859156625115157811410289215285921 : Int) = (86854496645758615014969185098793693452851548934072180903603600213742879134602535730941668001 : Int) * 45336747933782847136662877328620139302645578159090288620685199590224658841 * 3565743682727889008567881 := rfl
  have hBridge15 : (q11EdgeS002G031082E0LogP3 * (q11EdgeS002G031082E0LogY ^ 2)) = N3.frac (86854496645758615014969185098793693452851548934072180903603600213742879134602535730941668001) (161659222540312862042740569441574018720338610852092022505897114886859156625115157811410289215285921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (161659222540312862042740569441574018720338610852092022505897114886859156625115157811410289215285921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (161659222540312862042740569441574018720338610852092022505897114886859156625115157811410289215285921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86854496645758615014969185098793693452851548934072180903603600213742879134602535730941668001 : Int) * 161659222540312862042740569441574018720338610852092022505897114886859156625115157811410289215285921 = (86854496645758615014969185098793693452851548934072180903603600213742879134602535730941668001 : Int) * 161659222540312862042740569441574018720338610852092022505897114886859156625115157811410289215285921 := rfl
  have hBridge19 : (q11EdgeS002G031082E0LogP3 * (q11EdgeS002G031082E0LogY ^ 2)) = q11EdgeS002G031082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E0LogY ^ 2) 3 q11EdgeS002G031082E0LogP3 q11EdgeS002G031082E0LogP4 q11EdgeS002G031082E0LogP3_exact hBridge19
theorem q11EdgeS002G031082E0LogP5_exact : (q11EdgeS002G031082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G031082E0LogP5 := by
  have hBridge1 : q11EdgeS002G031082E0LogP5 = N3.frac (8384755144640239956320630743654348222765442817600215651160526855853467950775013934624799251556557838764846307446249) (576435351527822549352962569568721520489273110306474961935156352805674177497582119739105351107736418060310175922922152103401) := rfl
  have hBridge2 : q11EdgeS002G031082E0LogP4 = N3.frac (86854496645758615014969185098793693452851548934072180903603600213742879134602535730941668001) (161659222540312862042740569441574018720338610852092022505897114886859156625115157811410289215285921) := rfl
  have hBridge3 : q11EdgeS002G031082E0LogY = N3.frac (-310705569693) (1888317685859) := rfl
  have hInt4 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310705569693 : Int) * (-310705569693 : Int) * (3565743682727889008567881 : Int) = (96537951038251680114249 : Int) * 1888317685859 * 1888317685859 := rfl
  have hBridge8 : (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) = N3.frac (96537951038251680114249) (3565743682727889008567881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E0LogY ^ 2) = (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) := pow_two q11EdgeS002G031082E0LogY
  have hBridge10 : (q11EdgeS002G031082E0LogY ^ 2) = N3.frac (96537951038251680114249) (3565743682727889008567881) := hBridge9.trans hBridge8
  have hInt11 : (161659222540312862042740569441574018720338610852092022505897114886859156625115157811410289215285921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (576435351527822549352962569568721520489273110306474961935156352805674177497582119739105351107736418060310175922922152103401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86854496645758615014969185098793693452851548934072180903603600213742879134602535730941668001 : Int) * (96537951038251680114249 : Int) * (576435351527822549352962569568721520489273110306474961935156352805674177497582119739105351107736418060310175922922152103401 : Int) = (8384755144640239956320630743654348222765442817600215651160526855853467950775013934624799251556557838764846307446249 : Int) * 161659222540312862042740569441574018720338610852092022505897114886859156625115157811410289215285921 * 3565743682727889008567881 := rfl
  have hBridge15 : (q11EdgeS002G031082E0LogP4 * (q11EdgeS002G031082E0LogY ^ 2)) = N3.frac (8384755144640239956320630743654348222765442817600215651160526855853467950775013934624799251556557838764846307446249) (576435351527822549352962569568721520489273110306474961935156352805674177497582119739105351107736418060310175922922152103401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (576435351527822549352962569568721520489273110306474961935156352805674177497582119739105351107736418060310175922922152103401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (576435351527822549352962569568721520489273110306474961935156352805674177497582119739105351107736418060310175922922152103401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8384755144640239956320630743654348222765442817600215651160526855853467950775013934624799251556557838764846307446249 : Int) * 576435351527822549352962569568721520489273110306474961935156352805674177497582119739105351107736418060310175922922152103401 = (8384755144640239956320630743654348222765442817600215651160526855853467950775013934624799251556557838764846307446249 : Int) * 576435351527822549352962569568721520489273110306474961935156352805674177497582119739105351107736418060310175922922152103401 := rfl
  have hBridge19 : (q11EdgeS002G031082E0LogP4 * (q11EdgeS002G031082E0LogY ^ 2)) = q11EdgeS002G031082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E0LogY ^ 2) 4 q11EdgeS002G031082E0LogP4 q11EdgeS002G031082E0LogP5 q11EdgeS002G031082E0LogP4_exact hBridge19
theorem q11EdgeS002G031082E0LogP6_exact : (q11EdgeS002G031082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G031082E0LogP6 := by
  have hBridge1 : q11EdgeS002G031082E0LogP6 = N3.frac (809447081621008369160605255472390549040371303876349619941038928231757292062940722942830518462506962419076275391786593818459459727746502001) (2055420713211363259099524194131684590275676574194246003890497797872765697989868732353452423171741878584726553117273105789893419231536621974839463281) := rfl
  have hBridge2 : q11EdgeS002G031082E0LogP5 = N3.frac (8384755144640239956320630743654348222765442817600215651160526855853467950775013934624799251556557838764846307446249) (576435351527822549352962569568721520489273110306474961935156352805674177497582119739105351107736418060310175922922152103401) := rfl
  have hBridge3 : q11EdgeS002G031082E0LogY = N3.frac (-310705569693) (1888317685859) := rfl
  have hInt4 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310705569693 : Int) * (-310705569693 : Int) * (3565743682727889008567881 : Int) = (96537951038251680114249 : Int) * 1888317685859 * 1888317685859 := rfl
  have hBridge8 : (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) = N3.frac (96537951038251680114249) (3565743682727889008567881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E0LogY ^ 2) = (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) := pow_two q11EdgeS002G031082E0LogY
  have hBridge10 : (q11EdgeS002G031082E0LogY ^ 2) = N3.frac (96537951038251680114249) (3565743682727889008567881) := hBridge9.trans hBridge8
  have hInt11 : (576435351527822549352962569568721520489273110306474961935156352805674177497582119739105351107736418060310175922922152103401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2055420713211363259099524194131684590275676574194246003890497797872765697989868732353452423171741878584726553117273105789893419231536621974839463281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8384755144640239956320630743654348222765442817600215651160526855853467950775013934624799251556557838764846307446249 : Int) * (96537951038251680114249 : Int) * (2055420713211363259099524194131684590275676574194246003890497797872765697989868732353452423171741878584726553117273105789893419231536621974839463281 : Int) = (809447081621008369160605255472390549040371303876349619941038928231757292062940722942830518462506962419076275391786593818459459727746502001 : Int) * 576435351527822549352962569568721520489273110306474961935156352805674177497582119739105351107736418060310175922922152103401 * 3565743682727889008567881 := rfl
  have hBridge15 : (q11EdgeS002G031082E0LogP5 * (q11EdgeS002G031082E0LogY ^ 2)) = N3.frac (809447081621008369160605255472390549040371303876349619941038928231757292062940722942830518462506962419076275391786593818459459727746502001) (2055420713211363259099524194131684590275676574194246003890497797872765697989868732353452423171741878584726553117273105789893419231536621974839463281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2055420713211363259099524194131684590275676574194246003890497797872765697989868732353452423171741878584726553117273105789893419231536621974839463281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2055420713211363259099524194131684590275676574194246003890497797872765697989868732353452423171741878584726553117273105789893419231536621974839463281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (809447081621008369160605255472390549040371303876349619941038928231757292062940722942830518462506962419076275391786593818459459727746502001 : Int) * 2055420713211363259099524194131684590275676574194246003890497797872765697989868732353452423171741878584726553117273105789893419231536621974839463281 = (809447081621008369160605255472390549040371303876349619941038928231757292062940722942830518462506962419076275391786593818459459727746502001 : Int) * 2055420713211363259099524194131684590275676574194246003890497797872765697989868732353452423171741878584726553117273105789893419231536621974839463281 := rfl
  have hBridge19 : (q11EdgeS002G031082E0LogP5 * (q11EdgeS002G031082E0LogY ^ 2)) = q11EdgeS002G031082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E0LogY ^ 2) 5 q11EdgeS002G031082E0LogP5 q11EdgeS002G031082E0LogP6 q11EdgeS002G031082E0LogP5_exact hBridge19
def q11EdgeS002G031082E0LogPositive : QI := ⟨((480305337701 : Rat) / 274877906944), ((1921221351099 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G031082E0LogPositive_exact : logPos q11EdgeS002G031082E0LogArgument q11EdgeS002G031082E0LogK = q11EdgeS002G031082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G031082E0LogArgument q11EdgeS002G031082E0LogK q11EdgeS002G031082E0LogDown q11EdgeS002G031082E0LogUp q11EdgeS002G031082E0LogY q11EdgeS002G031082E0LogH0 q11EdgeS002G031082E0LogP6 q11EdgeS002G031082E0LogPositive
    q11EdgeS002G031082E0LogDown_exact q11EdgeS002G031082E0LogUp_exact q11EdgeS002G031082E0LogY_exact q11EdgeS002G031082E0LogH0_exact q11EdgeS002G031082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082E0LogDown = N3.frac (788806058083) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G031082E0LogUp = N3.frac (197201514521) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G031082E0LogY = N3.frac (-310705569693) (1888317685859) := rfl
  have hBridge7 : q11EdgeS002G031082E0LogH0 = N3.frac (223963589115396473390850433384316833636763591910673184261475451622079586282090231372687084005494406458495437077046644418977772) (221927610338211681500890589283957785388370147467992860345035195830184558336569116099555560176478520953219417730325028559809385) := rfl
  have hBridge8 : q11EdgeS002G031082E0LogP6 = N3.frac (809447081621008369160605255472390549040371303876349619941038928231757292062940722942830518462506962419076275391786593818459459727746502001) (2055420713211363259099524194131684590275676574194246003890497797872765697989868732353452423171741878584726553117273105789893419231536621974839463281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (788806058083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 788806058082 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G031082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1888317685859 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1888317685858 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-310705569693 : Int) * 1 < (0 : Int) * 1888317685859 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310705569692 rfl
  have hBridge16 : q11EdgeS002G031082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G031082E0LogY) = N3.frac (310705569693) (1888317685859) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-310705569693) (1888317685859))
  have hInt18 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (221927610338211681500890589283957785388370147467992860345035195830184558336569116099555560176478520953219417730325028559809385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (419069831582069766732242877404233989137213680438478846318271029269960991538986179766721855650844338330202333684390792057967341457349986715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-310705569693 : Int) * (223963589115396473390850433384316833636763591910673184261475451622079586282090231372687084005494406458495437077046644418977772 : Int) * (419069831582069766732242877404233989137213680438478846318271029269960991538986179766721855650844338330202333684390792057967341457349986715 : Int) = (-69586734546588235182467299358430107806720536853366678083100091668972698793162593141480921836150087900811723336664812388132487629963863996 : Int) * 1888317685859 * 221927610338211681500890589283957785388370147467992860345035195830184558336569116099555560176478520953219417730325028559809385 := rfl
  have hBridge22 : (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogH0) = N3.frac (-69586734546588235182467299358430107806720536853366678083100091668972698793162593141480921836150087900811723336664812388132487629963863996) (419069831582069766732242877404233989137213680438478846318271029269960991538986179766721855650844338330202333684390792057967341457349986715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (419069831582069766732242877404233989137213680438478846318271029269960991538986179766721855650844338330202333684390792057967341457349986715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (419069831582069766732242877404233989137213680438478846318271029269960991538986179766721855650844338330202333684390792057967341457349986715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-69586734546588235182467299358430107806720536853366678083100091668972698793162593141480921836150087900811723336664812388132487629963863996 : Int) * (419069831582069766732242877404233989137213680438478846318271029269960991538986179766721855650844338330202333684390792057967341457349986715 : Int) = (-139173469093176470364934598716860215613441073706733356166200183337945397586325186282961843672300175801623446673329624776264975259927727992 : Int) * 1 * 419069831582069766732242877404233989137213680438478846318271029269960991538986179766721855650844338330202333684390792057967341457349986715 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogH0)) = N3.frac (-139173469093176470364934598716860215613441073706733356166200183337945397586325186282961843672300175801623446673329624776264975259927727992) (419069831582069766732242877404233989137213680438478846318271029269960991538986179766721855650844338330202333684390792057967341457349986715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2055420713211363259099524194131684590275676574194246003890497797872765697989868732353452423171741878584726553117273105789893419231536621974839463281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3881287284637936777765429750430724513418656163438015531619863112518636455748343812704853122572919613091188194844718793765669235673548160120138941825807523443379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (310705569693 : Int) * (809447081621008369160605255472390549040371303876349619941038928231757292062940722942830518462506962419076275391786593818459459727746502001 : Int) * (3881287284637936777765429750430724513418656163438015531619863112518636455748343812704853122572919613091188194844718793765669235673548160120138941825807523443379 : Int) = (251499716631391675257166708114238911372177620427150427893024533266538290564922984534841431708839780219398035556425610405444438654334467583308669455693 : Int) * 1888317685859 * 2055420713211363259099524194131684590275676574194246003890497797872765697989868732353452423171741878584726553117273105789893419231536621974839463281 := rfl
  have hBridge32 : ((-q11EdgeS002G031082E0LogY) * q11EdgeS002G031082E0LogP6) = N3.frac (251499716631391675257166708114238911372177620427150427893024533266538290564922984534841431708839780219398035556425610405444438654334467583308669455693) (3881287284637936777765429750430724513418656163438015531619863112518636455748343812704853122572919613091188194844718793765669235673548160120138941825807523443379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1888317685859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-310705569693 : Int) * (-310705569693 : Int) * (3565743682727889008567881 : Int) = (96537951038251680114249 : Int) * 1888317685859 * 1888317685859 := rfl
  have hBridge37 : (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) = N3.frac (96537951038251680114249) (3565743682727889008567881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G031082E0LogY ^ 2) = (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogY) := pow_two q11EdgeS002G031082E0LogY
  have hBridge39 : (q11EdgeS002G031082E0LogY ^ 2) = N3.frac (96537951038251680114249) (3565743682727889008567881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3565743682727889008567881 - (96537951038251680114249 : Int) * 1) * (3565743682727889008567881 : Int) = (3469205731689637328453632 : Int) * 1 * 3565743682727889008567881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G031082E0LogY ^ 2)) = N3.frac (3469205731689637328453632) (3565743682727889008567881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3881287284637936777765429750430724513418656163438015531619863112518636455748343812704853122572919613091188194844718793765669235673548160120138941825807523443379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3565743682727889008567881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3776206394033058261498966818840892728888783767965662201227389716879845517433997343364871911854355885907086923792299789709100237327922722704421235075191394009088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3469205731689637328453632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (251499716631391675257166708114238911372177620427150427893024533266538290564922984534841431708839780219398035556425610405444438654334467583308669455693 : Int) * 3565743682727889008567881 * (3776206394033058261498966818840892728888783767965662201227389716879845517433997343364871911854355885907086923792299789709100237327922722704421235075191394009088 : Int) = (251499716631391675257166708114238911372177620427150427893024533266538290564922984534841431708839780219398035556425610405444438654334467583308669455693 : Int) * 3881287284637936777765429750430724513418656163438015531619863112518636455748343812704853122572919613091188194844718793765669235673548160120138941825807523443379 * (3469205731689637328453632 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G031082E0LogY) * q11EdgeS002G031082E0LogP6) / ((1 : Rat) - (q11EdgeS002G031082E0LogY ^ 2))) = N3.frac (251499716631391675257166708114238911372177620427150427893024533266538290564922984534841431708839780219398035556425610405444438654334467583308669455693) (3776206394033058261498966818840892728888783767965662201227389716879845517433997343364871911854355885907086923792299789709100237327922722704421235075191394009088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3776206394033058261498966818840892728888783767965662201227389716879845517433997343364871911854355885907086923792299789709100237327922722704421235075191394009088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1888103197016529130749483409420446364444391883982831100613694858439922758716998671682435955927177942953543461896149894854550118663961361352210617537595697004544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (251499716631391675257166708114238911372177620427150427893024533266538290564922984534841431708839780219398035556425610405444438654334467583308669455693 : Int) * (1888103197016529130749483409420446364444391883982831100613694858439922758716998671682435955927177942953543461896149894854550118663961361352210617537595697004544 : Int) = (251499716631391675257166708114238911372177620427150427893024533266538290564922984534841431708839780219398035556425610405444438654334467583308669455693 : Int) * 1 * 3776206394033058261498966818840892728888783767965662201227389716879845517433997343364871911854355885907086923792299789709100237327922722704421235075191394009088 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G031082E0LogY) * q11EdgeS002G031082E0LogP6) / ((1 : Rat) - (q11EdgeS002G031082E0LogY ^ 2)))) = N3.frac (251499716631391675257166708114238911372177620427150427893024533266538290564922984534841431708839780219398035556425610405444438654334467583308669455693) (1888103197016529130749483409420446364444391883982831100613694858439922758716998671682435955927177942953543461896149894854550118663961361352210617537595697004544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G031082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G031082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G031082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G031082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((197201514521 : Int) * 1099511627776 - (788806058083 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G031082E0LogUp - q11EdgeS002G031082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (788806058083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (788806058083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (788806058083 : Int) = (1 : Int) * 1099511627776 * (788806058083 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G031082E0LogUp - q11EdgeS002G031082E0LogDown) / q11EdgeS002G031082E0LogDown) = N3.frac (1) (788806058083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (419069831582069766732242877404233989137213680438478846318271029269960991538986179766721855650844338330202333684390792057967341457349986715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1888103197016529130749483409420446364444391883982831100613694858439922758716998671682435955927177942953543461896149894854550118663961361352210617537595697004544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (726919730851363715338551112626871850311090875333389973736272520499370262106044488597737843031963508037114232830017709519001795685625124120601087751974343346749440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-139173469093176470364934598716860215613441073706733356166200183337945397586325186282961843672300175801623446673329624776264975259927727992 : Int) * 1888103197016529130749483409420446364444391883982831100613694858439922758716998671682435955927177942953543461896149894854550118663961361352210617537595697004544 - (251499716631391675257166708114238911372177620427150427893024533266538290564922984534841431708839780219398035556425610405444438654334467583308669455693 : Int) * 419069831582069766732242877404233989137213680438478846318271029269960991538986179766721855650844338330202333684390792057967341457349986715) * (726919730851363715338551112626871850311090875333389973736272520499370262106044488597737843031963508037114232830017709519001795685625124120601087751974343346749440 : Int) = (-241410698435416592603798352221677790869221567410526828257635421254771628930731946893387155609630841479568779497269615839766671806884273032121179626886447980675277 : Int) * 419069831582069766732242877404233989137213680438478846318271029269960991538986179766721855650844338330202333684390792057967341457349986715 * 1888103197016529130749483409420446364444391883982831100613694858439922758716998671682435955927177942953543461896149894854550118663961361352210617537595697004544 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082E0LogY) * q11EdgeS002G031082E0LogP6) / ((1 : Rat) - (q11EdgeS002G031082E0LogY ^ 2))))) = N3.frac (-241410698435416592603798352221677790869221567410526828257635421254771628930731946893387155609630841479568779497269615839766671806884273032121179626886447980675277) (726919730851363715338551112626871850311090875333389973736272520499370262106044488597737843031963508037114232830017709519001795685625124120601087751974343346749440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G031082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (726919730851363715338551112626871850311090875333389973736272520499370262106044488597737843031963508037114232830017709519001795685625124120601087751974343346749440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (69324467740188952955107795012175736456975066693629262326838733720719362459759186610959801009365416339599059374810954048061542099535477077541455054471430144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-241410698435416592603798352221677790869221567410526828257635421254771628930731946893387155609630841479568779497269615839766671806884273032121179626886447980675277 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 726919730851363715338551112626871850311090875333389973736272520499370262106044488597737843031963508037114232830017709519001795685625124120601087751974343346749440) * (69324467740188952955107795012175736456975066693629262326838733720719362459759186610959801009365416339599059374810954048061542099535477077541455054471430144000000000000000000000 : Int) = (121133459793437439304217113881379431717805179896015061934963219476506070907118598755899207966090885141876160598886971906188547062208047019043981491860507669896722833782256270019 : Int) * 726919730851363715338551112626871850311090875333389973736272520499370262106044488597737843031963508037114232830017709519001795685625124120601087751974343346749440 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082E0LogY) * q11EdgeS002G031082E0LogP6) / ((1 : Rat) - (q11EdgeS002G031082E0LogY ^ 2))))) + ((q11EdgeS002G031082E0LogK : Rat) * L2.lo)) = N3.frac (121133459793437439304217113881379431717805179896015061934963219476506070907118598755899207966090885141876160598886971906188547062208047019043981491860507669896722833782256270019) (69324467740188952955107795012175736456975066693629262326838733720719362459759186610959801009365416339599059374810954048061542099535477077541455054471430144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (419069831582069766732242877404233989137213680438478846318271029269960991538986179766721855650844338330202333684390792057967341457349986715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1888103197016529130749483409420446364444391883982831100613694858439922758716998671682435955927177942953543461896149894854550118663961361352210617537595697004544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (726919730851363715338551112626871850311090875333389973736272520499370262106044488597737843031963508037114232830017709519001795685625124120601087751974343346749440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-139173469093176470364934598716860215613441073706733356166200183337945397586325186282961843672300175801623446673329624776264975259927727992 : Int) * 1888103197016529130749483409420446364444391883982831100613694858439922758716998671682435955927177942953543461896149894854550118663961361352210617537595697004544 + (251499716631391675257166708114238911372177620427150427893024533266538290564922984534841431708839780219398035556425610405444438654334467583308669455693 : Int) * 419069831582069766732242877404233989137213680438478846318271029269960991538986179766721855650844338330202333684390792057967341457349986715) * (726919730851363715338551112626871850311090875333389973736272520499370262106044488597737843031963508037114232830017709519001795685625124120601087751974343346749440 : Int) = (-241410698241761810797626762273659425621257605653950060528729591777142738315497463158396457517802939063762148728333128461318951794692055268283639587738772499791667 : Int) * 419069831582069766732242877404233989137213680438478846318271029269960991538986179766721855650844338330202333684390792057967341457349986715 * 1888103197016529130749483409420446364444391883982831100613694858439922758716998671682435955927177942953543461896149894854550118663961361352210617537595697004544 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082E0LogY) * q11EdgeS002G031082E0LogP6) / ((1 : Rat) - (q11EdgeS002G031082E0LogY ^ 2))))) = N3.frac (-241410698241761810797626762273659425621257605653950060528729591777142738315497463158396457517802939063762148728333128461318951794692055268283639587738772499791667) (726919730851363715338551112626871850311090875333389973736272520499370262106044488597737843031963508037114232830017709519001795685625124120601087751974343346749440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (726919730851363715338551112626871850311090875333389973736272520499370262106044488597737843031963508037114232830017709519001795685625124120601087751974343346749440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (788806058083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (726919730851363715338551112626871850311090875333389973736272520499370262106044488597737843031963508037114232830017709519001795685625124120601087751974343346749440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-241410698241761810797626762273659425621257605653950060528729591777142738315497463158396457517802939063762148728333128461318951794692055268283639587738772499791667 : Int) * 788806058083 + (1 : Int) * 726919730851363715338551112626871850311090875333389973736272520499370262106044488597737843031963508037114232830017709519001795685625124120601087751974343346749440) * (726919730851363715338551112626871850311090875333389973736272520499370262106044488597737843031963508037114232830017709519001795685625124120601087751974343346749440 : Int) = (-241410698240840266492277530868549495664301383008048773097537496245661248867572347656902350202042786856837958403640659585933434924254932059172403403794089249799987 : Int) * 726919730851363715338551112626871850311090875333389973736272520499370262106044488597737843031963508037114232830017709519001795685625124120601087751974343346749440 * 788806058083 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082E0LogY) * q11EdgeS002G031082E0LogP6) / ((1 : Rat) - (q11EdgeS002G031082E0LogY ^ 2))))) + ((q11EdgeS002G031082E0LogUp - q11EdgeS002G031082E0LogDown) / q11EdgeS002G031082E0LogDown)) = N3.frac (-241410698240840266492277530868549495664301383008048773097537496245661248867572347656902350202042786856837958403640659585933434924254932059172403403794089249799987) (726919730851363715338551112626871850311090875333389973736272520499370262106044488597737843031963508037114232830017709519001795685625124120601087751974343346749440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G031082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (726919730851363715338551112626871850311090875333389973736272520499370262106044488597737843031963508037114232830017709519001795685625124120601087751974343346749440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (69324467740188952955107795012175736456975066693629262326838733720719362459759186610959801009365416339599059374810954048061542099535477077541455054471430144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-241410698240840266492277530868549495664301383008048773097537496245661248867572347656902350202042786856837958403640659585933434924254932059172403403794089249799987 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 726919730851363715338551112626871850311090875333389973736272520499370262106044488597737843031963508037114232830017709519001795685625124120601087751974343346749440) * (69324467740188952955107795012175736456975066693629262326838733720719362459759186610959801009365416339599059374810954048061542099535477077541455054471430144000000000000000000000 : Int) = (121133459811993683783749506435250814083121173943214184431666481580074200445117600907196101676599821841602650106822004443452854044355206032935752961944624996941886299592643216701 : Int) * 726919730851363715338551112626871850311090875333389973736272520499370262106044488597737843031963508037114232830017709519001795685625124120601087751974343346749440 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082E0LogY) * q11EdgeS002G031082E0LogP6) / ((1 : Rat) - (q11EdgeS002G031082E0LogY ^ 2))))) + ((q11EdgeS002G031082E0LogUp - q11EdgeS002G031082E0LogDown) / q11EdgeS002G031082E0LogDown)) + ((q11EdgeS002G031082E0LogK : Rat) * L2.hi)) = N3.frac (121133459811993683783749506435250814083121173943214184431666481580074200445117600907196101676599821841602650106822004443452854044355206032935752961944624996941886299592643216701) (69324467740188952955107795012175736456975066693629262326838733720719362459759186610959801009365416339599059374810954048061542099535477077541455054471430144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (69324467740188952955107795012175736456975066693629262326838733720719362459759186610959801009365416339599059374810954048061542099535477077541455054471430144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1921221350804 : Int) * 69324467740188952955107795012175736456975066693629262326838733720719362459759186610959801009365416339599059374810954048061542099535477077541455054471430144000000000000000000000 ≤ (121133459793437439304217113881379431717805179896015061934963219476506070907118598755899207966090885141876160598886971906188547062208047019043981491860507669896722833782256270019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46906097190354240310062321426670568629629775173685551313418184695814830726446907229667499094551994849308626060183098143889018840220030392309261376474361003836074194572876447744 rfl
  have hInt115 : (121133459793437439304217113881379431717805179896015061934963219476506070907118598755899207966090885141876160598886971906188547062208047019043981491860507669896722833782256270019 : Int) * 1099511627776 < ((1921221350804 : Int)+1) * 69324467740188952955107795012175736456975066693629262326838733720719362459759186610959801009365416339599059374810954048061542099535477077541455054471430144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22418370549834712645045473585505167827345291519943711013420549024904531733312279381292301914813421490290433314627855904172523259315446685232193677997069140163925805427123552255 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082E0LogY) * q11EdgeS002G031082E0LogP6) / ((1 : Rat) - (q11EdgeS002G031082E0LogY ^ 2))))) + ((q11EdgeS002G031082E0LogK : Rat) * L2.lo))) = N3.frac (1921221350804) 1099511627776 := root129_rdn_cert (1921221350804 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (69324467740188952955107795012175736456975066693629262326838733720719362459759186610959801009365416339599059374810954048061542099535477077541455054471430144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1921221351099 : Int)-1) * 69324467740188952955107795012175736456975066693629262326838733720719362459759186610959801009365416339599059374810954048061542099535477077541455054471430144000000000000000000000 < (121133459811993683783749506435250814083121173943214184431666481580074200445117600907196101676599821841602650106822004443452854044355206032935752961944624996941886299592643216701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68319154674876923735315982878893749722393517195707336366198476845231968793419476701623510452337403863018063368764155898980620514842415359505805265467729229020348909321218686975 rfl
  have hInt119 : (121133459811993683783749506435250814083121173943214184431666481580074200445117600907196101676599821841602650106822004443452854044355206032935752961944624996941886299592643216701 : Int) * 1099511627776 ≤ (1921221351099 : Int) * 69324467740188952955107795012175736456975066693629262326838733720719362459759186610959801009365416339599059374810954048061542099535477077541455054471430144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1005313065312029219791812133281986734581549497921925960640256875487393666339709909336290557028012476580996006046798149080921584693061718035649789003700914979651090678781313024 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082E0LogY) * q11EdgeS002G031082E0LogP6) / ((1 : Rat) - (q11EdgeS002G031082E0LogY ^ 2))))) + ((q11EdgeS002G031082E0LogUp - q11EdgeS002G031082E0LogDown) / q11EdgeS002G031082E0LogDown)) + ((q11EdgeS002G031082E0LogK : Rat) * L2.hi))) = N3.frac (1921221351099) 1099511627776 := root129_rup_cert (1921221351099 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G031082E0LogPositive.lo = N3.frac (480305337701) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G031082E0LogPositive.hi = N3.frac (1921221351099) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1921221350804 : Int) * 274877906944 = (480305337701 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082E0LogY) * q11EdgeS002G031082E0LogP6) / ((1 : Rat) - (q11EdgeS002G031082E0LogY ^ 2))))) + ((q11EdgeS002G031082E0LogK : Rat) * L2.lo))) = q11EdgeS002G031082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1921221351099 : Int) * 1099511627776 = (1921221351099 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G031082E0LogY * q11EdgeS002G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082E0LogY) * q11EdgeS002G031082E0LogP6) / ((1 : Rat) - (q11EdgeS002G031082E0LogY ^ 2))))) + ((q11EdgeS002G031082E0LogUp - q11EdgeS002G031082E0LogDown) / q11EdgeS002G031082E0LogDown)) + ((q11EdgeS002G031082E0LogK : Rat) * L2.hi))) = q11EdgeS002G031082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G031082E0LogValue : QI := ⟨((480305337701 : Rat) / 274877906944), ((1921221351099 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G031082E0LogValue_exact : logI q11EdgeS002G031082E0LogArgument = q11EdgeS002G031082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G031082E0LogArgument q11EdgeS002G031082E0LogK q11EdgeS002G031082E0LogPositive q11EdgeS002G031082E0LogValue q11EdgeS002G031082E0LogK_exact q11EdgeS002G031082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082E0LogArgument = N3.frac (372735380708310805824218622000551294161) (64944177496557835733102512254025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64944177496557835733102512254025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64944177496557835733102512254024999999 rfl
  have hInt7 : (0 : Int) * 64944177496557835733102512254025000000 < (372735380708310805824218622000551294161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372735380708310805824218622000551294160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G031082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082E0LogPositive.lo = N3.frac (480305337701) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G031082E0LogPositive.hi = N3.frac (1921221351099) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G031082E0LogValue.lo = N3.frac (480305337701) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G031082E0LogValue.hi = N3.frac (1921221351099) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (480305337701 : Int) * 274877906944 = (480305337701 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G031082E0LogPositive.lo = q11EdgeS002G031082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1921221351099 : Int) * 1099511627776 = (1921221351099 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G031082E0LogPositive.hi = q11EdgeS002G031082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G031082E0AtanMagnitude : Rat := ((19242368984993591369 : Rat) / 1570546578000000000)
def q11EdgeS002G031082E0AtanReduced : Rat := ((1570546578000000000 : Rat) / 19242368984993591369)
def q11EdgeS002G031082E0AtanRatio : Rat := ((1570546578000000000 : Rat) / 19242368984993591369)
def q11EdgeS002G031082E0AtanDown : Rat := ((44870624449 : Rat) / 549755813888)
def q11EdgeS002G031082E0AtanUp : Rat := ((89741248899 : Rat) / 1099511627776)
def q11EdgeS002G031082E0AtanIndex : Nat := 0
theorem q11EdgeS002G031082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G031082E0AtanArgument = q11EdgeS002G031082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G031082E0AtanArgument = N3.frac (19242368984993591369) (1570546578000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt5 : (0 : Int) * 1570546578000000000 ≤ (19242368984993591369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19242368984993591369 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G031082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G031082E0AtanMagnitude = N3.frac (19242368984993591369) (1570546578000000000) := rfl
  have hInt8 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19242368984993591369 : Int) * 1570546578000000000 = (19242368984993591369 : Int) * 1570546578000000000 := rfl
  have hBridge11 : q11EdgeS002G031082E0AtanArgument = q11EdgeS002G031082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G031082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G031082E0AtanMagnitude = q11EdgeS002G031082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G031082E0AtanMagnitude = N3.frac (19242368984993591369) (1570546578000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt5 : (1 : Int) * 1570546578000000000 < (19242368984993591369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17671822406993591368 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G031082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19242368984993591369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19242368984993591369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1570546578000000000 * (19242368984993591369 : Int) = (1570546578000000000 : Int) * 1 * (19242368984993591369 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G031082E0AtanMagnitude) = N3.frac (1570546578000000000) (19242368984993591369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G031082E0AtanReduced = N3.frac (1570546578000000000) (19242368984993591369) := rfl
  have hInt14 : (19242368984993591369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19242368984993591369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1570546578000000000 : Int) * 19242368984993591369 = (1570546578000000000 : Int) * 19242368984993591369 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G031082E0AtanMagnitude) = q11EdgeS002G031082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G031082E0AtanIndex_exact : atIdx q11EdgeS002G031082E0AtanReduced = q11EdgeS002G031082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G031082E0AtanReduced = N3.frac (1570546578000000000) (19242368984993591369) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19242368984993591369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19242368984993591368 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1570546578000000000 : Int) * 8 < (1 : Int) * 19242368984993591369 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6677996360993591368 rfl
  have hBridge13 : q11EdgeS002G031082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G031082E0AtanIndex]
theorem q11EdgeS002G031082E0AtanRatio_exact : (q11EdgeS002G031082E0AtanReduced - (q11EdgeS002G031082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G031082E0AtanReduced * ((q11EdgeS002G031082E0AtanIndex : Rat) / 4)) = q11EdgeS002G031082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G031082E0AtanReduced = N3.frac (1570546578000000000) (19242368984993591369) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G031082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G031082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G031082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G031082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19242368984993591369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19242368984993591369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1570546578000000000 : Int) * 1 - (0 : Int) * 19242368984993591369) * (19242368984993591369 : Int) = (1570546578000000000 : Int) * 19242368984993591369 * 1 := rfl
  have hBridge16 : (q11EdgeS002G031082E0AtanReduced - ((q11EdgeS002G031082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1570546578000000000) (19242368984993591369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19242368984993591369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1570546578000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19242368984993591369 * 1 := rfl
  have hBridge22 : (q11EdgeS002G031082E0AtanReduced * ((q11EdgeS002G031082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G031082E0AtanReduced * ((q11EdgeS002G031082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19242368984993591369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19242368984993591369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1570546578000000000 : Int) * 1 * (19242368984993591369 : Int) = (1570546578000000000 : Int) * 19242368984993591369 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082E0AtanReduced - ((q11EdgeS002G031082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082E0AtanReduced * ((q11EdgeS002G031082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1570546578000000000) (19242368984993591369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G031082E0AtanRatio = N3.frac (1570546578000000000) (19242368984993591369) := rfl
  have hInt35 : (19242368984993591369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19242368984993591369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1570546578000000000 : Int) * 19242368984993591369 = (1570546578000000000 : Int) * 19242368984993591369 := rfl
  have hBridge38 : ((q11EdgeS002G031082E0AtanReduced - ((q11EdgeS002G031082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082E0AtanReduced * ((q11EdgeS002G031082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G031082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G031082E0AtanDown_exact : rdn q11EdgeS002G031082E0AtanRatio = q11EdgeS002G031082E0AtanDown := by
  have hBridge1 : q11EdgeS002G031082E0AtanRatio = N3.frac (1570546578000000000) (19242368984993591369) := rfl
  have hInt2 : 0 < (19242368984993591369 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (89741248898 : Int) * 19242368984993591369 ≤ (1570546578000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5341040547666438638 rfl
  have hInt4 : (1570546578000000000 : Int) * 1099511627776 < ((89741248898 : Int)+1) * 19242368984993591369 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13901328437327152730 rfl
  have hBridge5 : (rdn q11EdgeS002G031082E0AtanRatio) = N3.frac (89741248898) 1099511627776 := root129_rdn_cert (89741248898 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082E0AtanDown = N3.frac (44870624449) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89741248898 : Int) * 549755813888 = (44870624449 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G031082E0AtanRatio) = q11EdgeS002G031082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G031082E0AtanUp_exact : rup q11EdgeS002G031082E0AtanRatio = q11EdgeS002G031082E0AtanUp := by
  have hBridge1 : q11EdgeS002G031082E0AtanRatio = N3.frac (1570546578000000000) (19242368984993591369) := rfl
  have hInt2 : 0 < (19242368984993591369 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((89741248899 : Int)-1) * 19242368984993591369 < (1570546578000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5341040547666438637 rfl
  have hInt4 : (1570546578000000000 : Int) * 1099511627776 ≤ (89741248899 : Int) * 19242368984993591369 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13901328437327152731 rfl
  have hBridge5 : (rup q11EdgeS002G031082E0AtanRatio) = N3.frac (89741248899) 1099511627776 := root129_rup_cert (89741248899 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082E0AtanUp = N3.frac (89741248899) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89741248899 : Int) * 1099511627776 = (89741248899 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G031082E0AtanRatio) = q11EdgeS002G031082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G031082E0AtanH0 : Rat := ((1245494751456407542334708881842203298978125285858137827897137719889985448579955075932826756325091260445677089355781887571 : Rat) / (495 * 2 ^ 390))
def q11EdgeS002G031082E0AtanH1 : Rat := ((1371233710682681807027960170464698815081522291093257687461291312413762879493761398746652718820909 : Rat) / (495 * 2 ^ 312))
def q11EdgeS002G031082E0AtanH2 : Rat := ((2720153558561293642105316863953046590278572843335306801444059938715733331 : Rat) / (495 * 2 ^ 234))
def q11EdgeS002G031082E0AtanH3 : Rat := ((8996441905533485798337966135409643498370807352639 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G031082E0AtanH4 : Rat := ((3306425647494241461459575 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G031082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082E0AtanP1 : Rat := ((2013372938443196553601 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G031082E0AtanP2 : Rat := ((4053670589255391738666662884599804066067201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G031082E0AtanP3 : Rat := ((8161550665769892131811951734006494708128400923007387993264540801 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G031082E0AtanP4 : Rat := ((16432245246194154880478475760339434585518965373990448249769014430606115222083047974401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G031082E0AtanP5 : Rat := ((33084237896549173391175652792095265819549187019986406932350219114504600965414934420157001750598067272368001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G031082E0AtanP6 : Rat := ((66610909269928969506328938553883171662074739292833671304208906961798638726940736040918465365821786442483595546241986621393721601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G031082E0AtanH6_exact : hsum (-q11EdgeS002G031082E0AtanDown ^ 2) 6 0 = q11EdgeS002G031082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G031082E0AtanDown = N3.frac (44870624449) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44870624449 : Int) * (44870624449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2013372938443196553601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E0AtanDown ^ 2) = (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) := pow_two q11EdgeS002G031082E0AtanDown
  have hBridge8 : (q11EdgeS002G031082E0AtanDown ^ 2) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082E0AtanDown ^ 2)) = N3.frac (-2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G031082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G031082E0AtanH5_exact : hsum (-q11EdgeS002G031082E0AtanDown ^ 2) 5 1 = q11EdgeS002G031082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G031082E0AtanDown = N3.frac (44870624449) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44870624449 : Int) * (44870624449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2013372938443196553601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E0AtanDown ^ 2) = (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) := pow_two q11EdgeS002G031082E0AtanDown
  have hBridge8 : (q11EdgeS002G031082E0AtanDown ^ 2) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082E0AtanDown ^ 2)) = N3.frac (-2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2013372938443196553601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082E0AtanDown ^ 2)) * q11EdgeS002G031082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082E0AtanDown ^ 2)) * q11EdgeS002G031082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082E0AtanDown ^ 2)) * q11EdgeS002G031082E0AtanH6)) = q11EdgeS002G031082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082E0AtanDown ^ 2) 5 0 q11EdgeS002G031082E0AtanH6 q11EdgeS002G031082E0AtanH5 q11EdgeS002G031082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f018dc7b54d37b1f : q11EdgeS002G031082E0AtanH4 = N3.frac (3306425647494241461459575) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G031082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E0AtanH4_exact : hsum (-q11EdgeS002G031082E0AtanDown ^ 2) 4 2 = q11EdgeS002G031082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G031082E0AtanDown = N3.frac (44870624449) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44870624449 : Int) * (44870624449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2013372938443196553601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E0AtanDown ^ 2) = (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) := pow_two q11EdgeS002G031082E0AtanDown
  have hBridge8 : (q11EdgeS002G031082E0AtanDown ^ 2) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082E0AtanDown ^ 2)) = N3.frac (-2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082E0AtanH4 = N3.frac (3306425647494241461459575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f018dc7b54d37b1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2013372938443196553601 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2013372938443196553601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082E0AtanDown ^ 2)) * q11EdgeS002G031082E0AtanH5) = N3.frac (-2013372938443196553601) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2013372938443196553601 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3306425647494241461459575 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082E0AtanDown ^ 2)) * q11EdgeS002G031082E0AtanH5)) = N3.frac (3306425647494241461459575) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3306425647494241461459575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3306425647494241461459575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082E0AtanDown ^ 2)) * q11EdgeS002G031082E0AtanH5)) = q11EdgeS002G031082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082E0AtanDown ^ 2) 4 1 q11EdgeS002G031082E0AtanH5 q11EdgeS002G031082E0AtanH4 q11EdgeS002G031082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bea38200903d5f88 : q11EdgeS002G031082E0AtanH3 = N3.frac (8996441905533485798337966135409643498370807352639) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G031082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E0AtanH3_exact : hsum (-q11EdgeS002G031082E0AtanDown ^ 2) 3 3 = q11EdgeS002G031082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G031082E0AtanDown = N3.frac (44870624449) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44870624449 : Int) * (44870624449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2013372938443196553601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E0AtanDown ^ 2) = (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) := pow_two q11EdgeS002G031082E0AtanDown
  have hBridge8 : (q11EdgeS002G031082E0AtanDown ^ 2) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082E0AtanDown ^ 2)) = N3.frac (-2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082E0AtanH3 = N3.frac (8996441905533485798337966135409643498370807352639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bea38200903d5f88
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082E0AtanH4 = N3.frac (3306425647494241461459575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f018dc7b54d37b1f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2013372938443196553601 : Int) * (3306425647494241461459575 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6657067921639429721047681003193955107182179575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082E0AtanDown ^ 2)) * q11EdgeS002G031082E0AtanH4) = N3.frac (-6657067921639429721047681003193955107182179575) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6657067921639429721047681003193955107182179575 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8996441905533485798337966135409643498370807352639 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082E0AtanDown ^ 2)) * q11EdgeS002G031082E0AtanH4)) = N3.frac (8996441905533485798337966135409643498370807352639) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8996441905533485798337966135409643498370807352639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8996441905533485798337966135409643498370807352639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082E0AtanDown ^ 2)) * q11EdgeS002G031082E0AtanH4)) = q11EdgeS002G031082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082E0AtanDown ^ 2) 3 2 q11EdgeS002G031082E0AtanH4 q11EdgeS002G031082E0AtanH3 q11EdgeS002G031082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_01b2c35eb0534fd0 : q11EdgeS002G031082E0AtanH2 = N3.frac (2720153558561293642105316863953046590278572843335306801444059938715733331) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G031082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E0AtanH2_exact : hsum (-q11EdgeS002G031082E0AtanDown ^ 2) 2 4 = q11EdgeS002G031082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G031082E0AtanDown = N3.frac (44870624449) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44870624449 : Int) * (44870624449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2013372938443196553601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E0AtanDown ^ 2) = (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) := pow_two q11EdgeS002G031082E0AtanDown
  have hBridge8 : (q11EdgeS002G031082E0AtanDown ^ 2) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082E0AtanDown ^ 2)) = N3.frac (-2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082E0AtanH2 = N3.frac (2720153558561293642105316863953046590278572843335306801444059938715733331) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_01b2c35eb0534fd0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082E0AtanH3 = N3.frac (8996441905533485798337966135409643498370807352639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bea38200903d5f88
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2013372938443196553601 : Int) * (8996441905533485798337966135409643498370807352639 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-2587598953553923543769291501731097778413261928833254880059930781757577 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082E0AtanDown ^ 2)) * q11EdgeS002G031082E0AtanH3) = N3.frac (-2587598953553923543769291501731097778413261928833254880059930781757577) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-2587598953553923543769291501731097778413261928833254880059930781757577 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2720153558561293642105316863953046590278572843335306801444059938715733331 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082E0AtanDown ^ 2)) * q11EdgeS002G031082E0AtanH3)) = N3.frac (2720153558561293642105316863953046590278572843335306801444059938715733331) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2720153558561293642105316863953046590278572843335306801444059938715733331 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2720153558561293642105316863953046590278572843335306801444059938715733331 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082E0AtanDown ^ 2)) * q11EdgeS002G031082E0AtanH3)) = q11EdgeS002G031082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082E0AtanDown ^ 2) 2 3 q11EdgeS002G031082E0AtanH3 q11EdgeS002G031082E0AtanH2 q11EdgeS002G031082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fdb4da829110880a : q11EdgeS002G031082E0AtanH1 = N3.frac (1371233710682681807027960170464698815081522291093257687461291312413762879493761398746652718820909) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G031082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E0AtanH1_exact : hsum (-q11EdgeS002G031082E0AtanDown ^ 2) 1 5 = q11EdgeS002G031082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G031082E0AtanDown = N3.frac (44870624449) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44870624449 : Int) * (44870624449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2013372938443196553601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E0AtanDown ^ 2) = (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) := pow_two q11EdgeS002G031082E0AtanDown
  have hBridge8 : (q11EdgeS002G031082E0AtanDown ^ 2) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082E0AtanDown ^ 2)) = N3.frac (-2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082E0AtanH1 = N3.frac (1371233710682681807027960170464698815081522291093257687461291312413762879493761398746652718820909) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fdb4da829110880a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082E0AtanH2 = N3.frac (2720153558561293642105316863953046590278572843335306801444059938715733331) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_01b2c35eb0534fd0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2013372938443196553601 : Int) * (2720153558561293642105316863953046590278572843335306801444059938715733331 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-5476683563217269515706163589895321283502108081928668168637848877902178138292080760334563774931 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082E0AtanDown ^ 2)) * q11EdgeS002G031082E0AtanH2) = N3.frac (-5476683563217269515706163589895321283502108081928668168637848877902178138292080760334563774931) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-5476683563217269515706163589895321283502108081928668168637848877902178138292080760334563774931 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1371233710682681807027960170464698815081522291093257687461291312413762879493761398746652718820909 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082E0AtanDown ^ 2)) * q11EdgeS002G031082E0AtanH2)) = N3.frac (1371233710682681807027960170464698815081522291093257687461291312413762879493761398746652718820909) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1371233710682681807027960170464698815081522291093257687461291312413762879493761398746652718820909 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1371233710682681807027960170464698815081522291093257687461291312413762879493761398746652718820909 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082E0AtanDown ^ 2)) * q11EdgeS002G031082E0AtanH2)) = q11EdgeS002G031082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082E0AtanDown ^ 2) 1 4 q11EdgeS002G031082E0AtanH2 q11EdgeS002G031082E0AtanH1 q11EdgeS002G031082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_eb7d91cd17a92b6b : q11EdgeS002G031082E0AtanH0 = N3.frac (1245494751456407542334708881842203298978125285858137827897137719889985448579955075932826756325091260445677089355781887571) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G031082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E0AtanH0_exact : hsum (-q11EdgeS002G031082E0AtanDown ^ 2) 0 6 = q11EdgeS002G031082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G031082E0AtanDown = N3.frac (44870624449) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44870624449 : Int) * (44870624449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2013372938443196553601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082E0AtanDown ^ 2) = (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) := pow_two q11EdgeS002G031082E0AtanDown
  have hBridge8 : (q11EdgeS002G031082E0AtanDown ^ 2) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082E0AtanDown ^ 2)) = N3.frac (-2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082E0AtanH0 = N3.frac (1245494751456407542334708881842203298978125285858137827897137719889985448579955075932826756325091260445677089355781887571) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_eb7d91cd17a92b6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082E0AtanH1 = N3.frac (1371233710682681807027960170464698815081522291093257687461291312413762879493761398746652718820909) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fdb4da829110880a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2013372938443196553601 : Int) * (1371233710682681807027960170464698815081522291093257687461291312413762879493761398746652718820909 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-2760804845369559110291108530346386366800854230207522543464215156519017141076556236777198629662867055076885377138043309 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082E0AtanDown ^ 2)) * q11EdgeS002G031082E0AtanH1) = N3.frac (-2760804845369559110291108530346386366800854230207522543464215156519017141076556236777198629662867055076885377138043309) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-2760804845369559110291108530346386366800854230207522543464215156519017141076556236777198629662867055076885377138043309 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1245494751456407542334708881842203298978125285858137827897137719889985448579955075932826756325091260445677089355781887571 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082E0AtanDown ^ 2)) * q11EdgeS002G031082E0AtanH1)) = N3.frac (1245494751456407542334708881842203298978125285858137827897137719889985448579955075932826756325091260445677089355781887571) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1245494751456407542334708881842203298978125285858137827897137719889985448579955075932826756325091260445677089355781887571 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1245494751456407542334708881842203298978125285858137827897137719889985448579955075932826756325091260445677089355781887571 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082E0AtanDown ^ 2)) * q11EdgeS002G031082E0AtanH1)) = q11EdgeS002G031082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082E0AtanDown ^ 2) 0 5 q11EdgeS002G031082E0AtanH1 q11EdgeS002G031082E0AtanH0 q11EdgeS002G031082E0AtanH1_exact hBridge33
theorem q11EdgeS002G031082E0AtanP0_exact : (q11EdgeS002G031082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G031082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G031082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_050382a961c2948c : q11EdgeS002G031082E0AtanP1 = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G031082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E0AtanP1_exact : (q11EdgeS002G031082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G031082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G031082E0AtanP1 = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_050382a961c2948c
  have hBridge2 : q11EdgeS002G031082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082E0AtanDown = N3.frac (44870624449) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44870624449 : Int) * (44870624449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2013372938443196553601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E0AtanDown ^ 2) = (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) := pow_two q11EdgeS002G031082E0AtanDown
  have hBridge10 : (q11EdgeS002G031082E0AtanDown ^ 2) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2013372938443196553601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2013372938443196553601 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082E0AtanP0 * (q11EdgeS002G031082E0AtanDown ^ 2)) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2013372938443196553601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2013372938443196553601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082E0AtanP0 * (q11EdgeS002G031082E0AtanDown ^ 2)) = q11EdgeS002G031082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E0AtanDown ^ 2) 0 q11EdgeS002G031082E0AtanP0 q11EdgeS002G031082E0AtanP1 q11EdgeS002G031082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c3801952939d0e91 : q11EdgeS002G031082E0AtanP2 = N3.frac (4053670589255391738666662884599804066067201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G031082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E0AtanP2_exact : (q11EdgeS002G031082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G031082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G031082E0AtanP2 = N3.frac (4053670589255391738666662884599804066067201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c3801952939d0e91
  have hBridge2 : q11EdgeS002G031082E0AtanP1 = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_050382a961c2948c
  have hBridge3 : q11EdgeS002G031082E0AtanDown = N3.frac (44870624449) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44870624449 : Int) * (44870624449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2013372938443196553601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E0AtanDown ^ 2) = (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) := pow_two q11EdgeS002G031082E0AtanDown
  have hBridge10 : (q11EdgeS002G031082E0AtanDown ^ 2) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2013372938443196553601 : Int) * (2013372938443196553601 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4053670589255391738666662884599804066067201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082E0AtanP1 * (q11EdgeS002G031082E0AtanDown ^ 2)) = N3.frac (4053670589255391738666662884599804066067201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4053670589255391738666662884599804066067201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4053670589255391738666662884599804066067201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082E0AtanP1 * (q11EdgeS002G031082E0AtanDown ^ 2)) = q11EdgeS002G031082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E0AtanDown ^ 2) 1 q11EdgeS002G031082E0AtanP1 q11EdgeS002G031082E0AtanP2 q11EdgeS002G031082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f0e9ad53af0ada41 : q11EdgeS002G031082E0AtanP3 = N3.frac (8161550665769892131811951734006494708128400923007387993264540801) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G031082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E0AtanP3_exact : (q11EdgeS002G031082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G031082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G031082E0AtanP3 = N3.frac (8161550665769892131811951734006494708128400923007387993264540801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f0e9ad53af0ada41
  have hBridge2 : q11EdgeS002G031082E0AtanP2 = N3.frac (4053670589255391738666662884599804066067201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c3801952939d0e91
  have hBridge3 : q11EdgeS002G031082E0AtanDown = N3.frac (44870624449) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44870624449 : Int) * (44870624449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2013372938443196553601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E0AtanDown ^ 2) = (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) := pow_two q11EdgeS002G031082E0AtanDown
  have hBridge10 : (q11EdgeS002G031082E0AtanDown ^ 2) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4053670589255391738666662884599804066067201 : Int) * (2013372938443196553601 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (8161550665769892131811951734006494708128400923007387993264540801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082E0AtanP2 * (q11EdgeS002G031082E0AtanDown ^ 2)) = N3.frac (8161550665769892131811951734006494708128400923007387993264540801) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8161550665769892131811951734006494708128400923007387993264540801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (8161550665769892131811951734006494708128400923007387993264540801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082E0AtanP2 * (q11EdgeS002G031082E0AtanDown ^ 2)) = q11EdgeS002G031082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E0AtanDown ^ 2) 2 q11EdgeS002G031082E0AtanP2 q11EdgeS002G031082E0AtanP3 q11EdgeS002G031082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c88445f88dc07fd4 : q11EdgeS002G031082E0AtanP4 = N3.frac (16432245246194154880478475760339434585518965373990448249769014430606115222083047974401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G031082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E0AtanP4_exact : (q11EdgeS002G031082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G031082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G031082E0AtanP4 = N3.frac (16432245246194154880478475760339434585518965373990448249769014430606115222083047974401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c88445f88dc07fd4
  have hBridge2 : q11EdgeS002G031082E0AtanP3 = N3.frac (8161550665769892131811951734006494708128400923007387993264540801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f0e9ad53af0ada41
  have hBridge3 : q11EdgeS002G031082E0AtanDown = N3.frac (44870624449) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44870624449 : Int) * (44870624449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2013372938443196553601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E0AtanDown ^ 2) = (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) := pow_two q11EdgeS002G031082E0AtanDown
  have hBridge10 : (q11EdgeS002G031082E0AtanDown ^ 2) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8161550665769892131811951734006494708128400923007387993264540801 : Int) * (2013372938443196553601 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (16432245246194154880478475760339434585518965373990448249769014430606115222083047974401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082E0AtanP3 * (q11EdgeS002G031082E0AtanDown ^ 2)) = N3.frac (16432245246194154880478475760339434585518965373990448249769014430606115222083047974401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16432245246194154880478475760339434585518965373990448249769014430606115222083047974401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (16432245246194154880478475760339434585518965373990448249769014430606115222083047974401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082E0AtanP3 * (q11EdgeS002G031082E0AtanDown ^ 2)) = q11EdgeS002G031082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E0AtanDown ^ 2) 3 q11EdgeS002G031082E0AtanP3 q11EdgeS002G031082E0AtanP4 q11EdgeS002G031082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_743eedc85054963a : q11EdgeS002G031082E0AtanP5 = N3.frac (33084237896549173391175652792095265819549187019986406932350219114504600965414934420157001750598067272368001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G031082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E0AtanP5_exact : (q11EdgeS002G031082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G031082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G031082E0AtanP5 = N3.frac (33084237896549173391175652792095265819549187019986406932350219114504600965414934420157001750598067272368001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_743eedc85054963a
  have hBridge2 : q11EdgeS002G031082E0AtanP4 = N3.frac (16432245246194154880478475760339434585518965373990448249769014430606115222083047974401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c88445f88dc07fd4
  have hBridge3 : q11EdgeS002G031082E0AtanDown = N3.frac (44870624449) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44870624449 : Int) * (44870624449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2013372938443196553601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E0AtanDown ^ 2) = (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) := pow_two q11EdgeS002G031082E0AtanDown
  have hBridge10 : (q11EdgeS002G031082E0AtanDown ^ 2) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16432245246194154880478475760339434585518965373990448249769014430606115222083047974401 : Int) * (2013372938443196553601 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (33084237896549173391175652792095265819549187019986406932350219114504600965414934420157001750598067272368001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082E0AtanP4 * (q11EdgeS002G031082E0AtanDown ^ 2)) = N3.frac (33084237896549173391175652792095265819549187019986406932350219114504600965414934420157001750598067272368001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33084237896549173391175652792095265819549187019986406932350219114504600965414934420157001750598067272368001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (33084237896549173391175652792095265819549187019986406932350219114504600965414934420157001750598067272368001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082E0AtanP4 * (q11EdgeS002G031082E0AtanDown ^ 2)) = q11EdgeS002G031082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E0AtanDown ^ 2) 4 q11EdgeS002G031082E0AtanP4 q11EdgeS002G031082E0AtanP5 q11EdgeS002G031082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cb496013dddccd0a : q11EdgeS002G031082E0AtanP6 = N3.frac (66610909269928969506328938553883171662074739292833671304208906961798638726940736040918465365821786442483595546241986621393721601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G031082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E0AtanP6_exact : (q11EdgeS002G031082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G031082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G031082E0AtanP6 = N3.frac (66610909269928969506328938553883171662074739292833671304208906961798638726940736040918465365821786442483595546241986621393721601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cb496013dddccd0a
  have hBridge2 : q11EdgeS002G031082E0AtanP5 = N3.frac (33084237896549173391175652792095265819549187019986406932350219114504600965414934420157001750598067272368001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_743eedc85054963a
  have hBridge3 : q11EdgeS002G031082E0AtanDown = N3.frac (44870624449) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44870624449 : Int) * (44870624449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2013372938443196553601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082E0AtanDown ^ 2) = (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanDown) := pow_two q11EdgeS002G031082E0AtanDown
  have hBridge10 : (q11EdgeS002G031082E0AtanDown ^ 2) = N3.frac (2013372938443196553601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33084237896549173391175652792095265819549187019986406932350219114504600965414934420157001750598067272368001 : Int) * (2013372938443196553601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (66610909269928969506328938553883171662074739292833671304208906961798638726940736040918465365821786442483595546241986621393721601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082E0AtanP5 * (q11EdgeS002G031082E0AtanDown ^ 2)) = N3.frac (66610909269928969506328938553883171662074739292833671304208906961798638726940736040918465365821786442483595546241986621393721601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66610909269928969506328938553883171662074739292833671304208906961798638726940736040918465365821786442483595546241986621393721601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (66610909269928969506328938553883171662074739292833671304208906961798638726940736040918465365821786442483595546241986621393721601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082E0AtanP5 * (q11EdgeS002G031082E0AtanDown ^ 2)) = q11EdgeS002G031082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082E0AtanDown ^ 2) 5 q11EdgeS002G031082E0AtanP5 q11EdgeS002G031082E0AtanP6 q11EdgeS002G031082E0AtanP5_exact hBridge19
def q11EdgeS002G031082E0AtanSeries : QI := ⟨((219577092103580406486553489961583068561560653352306290947650301734730994021375382837079214653808775694070081744148236662949562270280323017925269822959278033 : Rat) / (6435 * 2 ^ 507)), ((219577092106035569074588898044044100551300421010974942569082580127998412498995235585244977670865950283605211075897902421563690554146780941177982685804210223 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS002G031082E0AtanShifted : QI := ⟨((219577092103580406486553489961583068561560653352306290947650301734730994021375382837079214653808775694070081744148236662949562270280323017925269822959278033 : Rat) / (6435 * 2 ^ 507)), ((219577092106035569074588898044044100551300421010974942569082580127998412498995235585244977670865950283605211075897902421563690554146780941177982685804210223 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS002G031082E0AtanPositive : QI := ⟨((76592357547452618971806328793551312367604313045926888046571958588858907072512630643142429813275457540015383746953600866846759147397258255911818774991710273041481828027853 : Rat) / (122737884521484375 * 2 ^ 507)), ((76592357547499447482119678325907965631978132170264722137184776295838490364646492946276067822235612765318392568059265490859216804329658030838902233171251032943498052088371 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS002G031082E0AtanValue : QI := ⟨((818783030367 : Rat) / 549755813888), ((25586969699 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_332485aa04336968 : q11EdgeS002G031082E0AtanSeries.lo = N3.frac (219577092103580406486553489961583068561560653352306290947650301734730994021375382837079214653808775694070081744148236662949562270280323017925269822959278033) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10bf287431e340dc : q11EdgeS002G031082E0AtanSeries.hi = N3.frac (219577092106035569074588898044044100551300421010974942569082580127998412498995235585244977670865950283605211075897902421563690554146780941177982685804210223) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E0AtanSeries_exact : atser q11EdgeS002G031082E0AtanRatio = q11EdgeS002G031082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G031082E0AtanRatio q11EdgeS002G031082E0AtanDown q11EdgeS002G031082E0AtanUp q11EdgeS002G031082E0AtanH0 q11EdgeS002G031082E0AtanP6 q11EdgeS002G031082E0AtanSeries
    q11EdgeS002G031082E0AtanDown_exact q11EdgeS002G031082E0AtanUp_exact q11EdgeS002G031082E0AtanH0_exact q11EdgeS002G031082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082E0AtanDown = N3.frac (44870624449) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G031082E0AtanUp = N3.frac (89741248899) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G031082E0AtanH0 = N3.frac (1245494751456407542334708881842203298978125285858137827897137719889985448579955075932826756325091260445677089355781887571) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_eb7d91cd17a92b6b
  have hBridge7 : q11EdgeS002G031082E0AtanP6 = N3.frac (66610909269928969506328938553883171662074739292833671304208906961798638726940736040918465365821786442483595546241986621393721601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cb496013dddccd0a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (44870624449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44870624449 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G031082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (44870624449 : Int) * (1245494751456407542334708881842203298978125285858137827897137719889985448579955075932826756325091260445677089355781887571 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (55886127245801058626791790894886219507156325167811273166053062031215694659305964561473147734042005303110025042006704423954681823379 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanH0) = N3.frac (55886127245801058626791790894886219507156325167811273166053062031215694659305964561473147734042005303110025042006704423954681823379) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44870624449 : Int) * (66610909269928969506328938553883171662074739292833671304208906961798638726940736040918465365821786442483595546241986621393721601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2988873094057395559624058730512088946269954762978323502113065897323648307875985225571691556459202779722961154598633194964240030924930022849 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanP6) = N3.frac (2988873094057395559624058730512088946269954762978323502113065897323648307875985225571691556459202779722961154598633194964240030924930022849) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2988873094057395559624058730512088946269954762978323502113065897323648307875985225571691556459202779722961154598633194964240030924930022849 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2988873094057395559624058730512088946269954762978323502113065897323648307875985225571691556459202779722961154598633194964240030924930022849 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanP6) / (13 : Rat)) = N3.frac (2988873094057395559624058730512088946269954762978323502113065897323648307875985225571691556459202779722961154598633194964240030924930022849) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((55886127245801058626791790894886219507156325167811273166053062031215694659305964561473147734042005303110025042006704423954681823379 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2988873094057395559624058730512088946269954762978323502113065897323648307875985225571691556459202779722961154598633194964240030924930022849 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (219577092103580406486553489961583068561560653352306290947650301734730994021375382837079214653808775694070081744148236662949562270280323017925269822959278033 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanH0) - ((q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanP6) / (13 : Rat))) = N3.frac (219577092103580406486553489961583068561560653352306290947650301734730994021375382837079214653808775694070081744148236662949562270280323017925269822959278033) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((55886127245801058626791790894886219507156325167811273166053062031215694659305964561473147734042005303110025042006704423954681823379 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2988873094057395559624058730512088946269954762978323502113065897323648307875985225571691556459202779722961154598633194964240030924930022849 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (219577092103583365470916606783187096379703860320363098202865650274998085956613733248904011879182091668710976354900162394492614917143337615555885503681898543 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanH0) + ((q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanP6) / (13 : Rat))) = N3.frac (219577092103583365470916606783187096379703860320363098202865650274998085956613733248904011879182091668710976354900162394492614917143337615555885503681898543) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((89741248899 : Int) * 549755813888 - (44870624449 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G031082E0AtanUp - q11EdgeS002G031082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((219577092103583365470916606783187096379703860320363098202865650274998085956613733248904011879182091668710976354900162394492614917143337615555885503681898543 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (219577092106035569074588898044044100551300421010974942569082580127998412498995235585244977670865950283605211075897902421563690554146780941177982685804210223 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanH0) + ((q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G031082E0AtanUp - q11EdgeS002G031082E0AtanDown)) = N3.frac (219577092106035569074588898044044100551300421010974942569082580127998412498995235585244977670865950283605211075897902421563690554146780941177982685804210223) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G031082E0AtanSeries.lo = N3.frac (219577092103580406486553489961583068561560653352306290947650301734730994021375382837079214653808775694070081744148236662949562270280323017925269822959278033) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_332485aa04336968
  have hBridge52 : q11EdgeS002G031082E0AtanSeries.hi = N3.frac (219577092106035569074588898044044100551300421010974942569082580127998412498995235585244977670865950283605211075897902421563690554146780941177982685804210223) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10bf287431e340dc
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (219577092103580406486553489961583068561560653352306290947650301734730994021375382837079214653808775694070081744148236662949562270280323017925269822959278033 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (219577092103580406486553489961583068561560653352306290947650301734730994021375382837079214653808775694070081744148236662949562270280323017925269822959278033 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanH0) - ((q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanP6) / (13 : Rat))) = q11EdgeS002G031082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (219577092106035569074588898044044100551300421010974942569082580127998412498995235585244977670865950283605211075897902421563690554146780941177982685804210223 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (219577092106035569074588898044044100551300421010974942569082580127998412498995235585244977670865950283605211075897902421563690554146780941177982685804210223 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanH0) + ((q11EdgeS002G031082E0AtanDown * q11EdgeS002G031082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G031082E0AtanUp - q11EdgeS002G031082E0AtanDown)) = q11EdgeS002G031082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_62b2f3cfb1f24566 : q11EdgeS002G031082E0AtanShifted.lo = N3.frac (219577092103580406486553489961583068561560653352306290947650301734730994021375382837079214653808775694070081744148236662949562270280323017925269822959278033) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_96595c3282a42faf : q11EdgeS002G031082E0AtanShifted.hi = N3.frac (219577092106035569074588898044044100551300421010974942569082580127998412498995235585244977670865950283605211075897902421563690554146780941177982685804210223) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E0AtanShifted_exact : atanS q11EdgeS002G031082E0AtanReduced = q11EdgeS002G031082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G031082E0AtanReduced q11EdgeS002G031082E0AtanRatio q11EdgeS002G031082E0AtanIndex q11EdgeS002G031082E0AtanSeries q11EdgeS002G031082E0AtanShifted
    q11EdgeS002G031082E0AtanIndex_exact q11EdgeS002G031082E0AtanRatio_exact q11EdgeS002G031082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082E0AtanSeries.lo = N3.frac (219577092103580406486553489961583068561560653352306290947650301734730994021375382837079214653808775694070081744148236662949562270280323017925269822959278033) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_332485aa04336968
  have hBridge5 : q11EdgeS002G031082E0AtanSeries.hi = N3.frac (219577092106035569074588898044044100551300421010974942569082580127998412498995235585244977670865950283605211075897902421563690554146780941177982685804210223) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10bf287431e340dc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (219577092103580406486553489961583068561560653352306290947650301734730994021375382837079214653808775694070081744148236662949562270280323017925269822959278033 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (219577092103580406486553489961583068561560653352306290947650301734730994021375382837079214653808775694070081744148236662949562270280323017925269822959278033 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G031082E0AtanSeries.lo) = N3.frac (219577092103580406486553489961583068561560653352306290947650301734730994021375382837079214653808775694070081744148236662949562270280323017925269822959278033) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (219577092106035569074588898044044100551300421010974942569082580127998412498995235585244977670865950283605211075897902421563690554146780941177982685804210223 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (219577092106035569074588898044044100551300421010974942569082580127998412498995235585244977670865950283605211075897902421563690554146780941177982685804210223 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G031082E0AtanSeries.hi) = N3.frac (219577092106035569074588898044044100551300421010974942569082580127998412498995235585244977670865950283605211075897902421563690554146780941177982685804210223) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G031082E0AtanShifted.lo = N3.frac (219577092103580406486553489961583068561560653352306290947650301734730994021375382837079214653808775694070081744148236662949562270280323017925269822959278033) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62b2f3cfb1f24566
  have hBridge17 : q11EdgeS002G031082E0AtanShifted.hi = N3.frac (219577092106035569074588898044044100551300421010974942569082580127998412498995235585244977670865950283605211075897902421563690554146780941177982685804210223) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_96595c3282a42faf
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (219577092103580406486553489961583068561560653352306290947650301734730994021375382837079214653808775694070081744148236662949562270280323017925269822959278033 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (219577092103580406486553489961583068561560653352306290947650301734730994021375382837079214653808775694070081744148236662949562270280323017925269822959278033 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G031082E0AtanSeries.lo) = q11EdgeS002G031082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (219577092106035569074588898044044100551300421010974942569082580127998412498995235585244977670865950283605211075897902421563690554146780941177982685804210223 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (219577092106035569074588898044044100551300421010974942569082580127998412498995235585244977670865950283605211075897902421563690554146780941177982685804210223 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G031082E0AtanSeries.hi) = q11EdgeS002G031082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G031082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4ffec6c12442ae64 : q11EdgeS002G031082E0AtanPositive.lo = N3.frac (76592357547452618971806328793551312367604313045926888046571958588858907072512630643142429813275457540015383746953600866846759147397258255911818774991710273041481828027853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a7751b7733fbdd3 : q11EdgeS002G031082E0AtanPositive.hi = N3.frac (76592357547499447482119678325907965631978132170264722137184776295838490364646492946276067822235612765318392568059265490859216804329658030838902233171251032943498052088371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082E0AtanPositive_exact : atanP q11EdgeS002G031082E0AtanMagnitude = q11EdgeS002G031082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G031082E0AtanMagnitude q11EdgeS002G031082E0AtanReduced q11EdgeS002G031082E0AtanShifted q11EdgeS002G031082E0AtanPositive
    q11EdgeS002G031082E0AtanReduced_exact q11EdgeS002G031082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082E0AtanMagnitude = N3.frac (19242368984993591369) (1570546578000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt7 : (1 : Int) * 1570546578000000000 < (19242368984993591369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17671822406993591368 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G031082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G031082E0AtanShifted.lo = N3.frac (219577092103580406486553489961583068561560653352306290947650301734730994021375382837079214653808775694070081744148236662949562270280323017925269822959278033) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62b2f3cfb1f24566
  have hBridge24 : q11EdgeS002G031082E0AtanShifted.hi = N3.frac (219577092106035569074588898044044100551300421010974942569082580127998412498995235585244977670865950283605211075897902421563690554146780941177982685804210223) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_96595c3282a42faf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (219577092106035569074588898044044100551300421010974942569082580127998412498995235585244977670865950283605211075897902421563690554146780941177982685804210223 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (76592357547452618971806328793551312367604313045926888046571958588858907072512630643142429813275457540015383746953600866846759147397258255911818774991710273041481828027853 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082E0AtanShifted.hi) = N3.frac (76592357547452618971806328793551312367604313045926888046571958588858907072512630643142429813275457540015383746953600866846759147397258255911818774991710273041481828027853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (219577092103580406486553489961583068561560653352306290947650301734730994021375382837079214653808775694070081744148236662949562270280323017925269822959278033 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (76592357547499447482119678325907965631978132170264722137184776295838490364646492946276067822235612765318392568059265490859216804329658030838902233171251032943498052088371 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082E0AtanShifted.lo) = N3.frac (76592357547499447482119678325907965631978132170264722137184776295838490364646492946276067822235612765318392568059265490859216804329658030838902233171251032943498052088371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G031082E0AtanPositive.lo = N3.frac (76592357547452618971806328793551312367604313045926888046571958588858907072512630643142429813275457540015383746953600866846759147397258255911818774991710273041481828027853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4ffec6c12442ae64
  have hBridge46 : q11EdgeS002G031082E0AtanPositive.hi = N3.frac (76592357547499447482119678325907965631978132170264722137184776295838490364646492946276067822235612765318392568059265490859216804329658030838902233171251032943498052088371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9a7751b7733fbdd3
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (76592357547452618971806328793551312367604313045926888046571958588858907072512630643142429813275457540015383746953600866846759147397258255911818774991710273041481828027853 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (76592357547452618971806328793551312367604313045926888046571958588858907072512630643142429813275457540015383746953600866846759147397258255911818774991710273041481828027853 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082E0AtanShifted.hi) = q11EdgeS002G031082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (76592357547499447482119678325907965631978132170264722137184776295838490364646492946276067822235612765318392568059265490859216804329658030838902233171251032943498052088371 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (76592357547499447482119678325907965631978132170264722137184776295838490364646492946276067822235612765318392568059265490859216804329658030838902233171251032943498052088371 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082E0AtanShifted.lo) = q11EdgeS002G031082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G031082E0AtanValue_exact : atanI q11EdgeS002G031082E0AtanArgument = q11EdgeS002G031082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G031082E0AtanArgument q11EdgeS002G031082E0AtanMagnitude q11EdgeS002G031082E0AtanPositive q11EdgeS002G031082E0AtanValue
    q11EdgeS002G031082E0AtanMagnitude_exact q11EdgeS002G031082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082E0AtanArgument = N3.frac (19242368984993591369) (1570546578000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt7 : (0 : Int) * 1570546578000000000 ≤ (19242368984993591369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19242368984993591369 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G031082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082E0AtanPositive.lo = N3.frac (76592357547452618971806328793551312367604313045926888046571958588858907072512630643142429813275457540015383746953600866846759147397258255911818774991710273041481828027853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4ffec6c12442ae64
  have hBridge10 : q11EdgeS002G031082E0AtanPositive.hi = N3.frac (76592357547499447482119678325907965631978132170264722137184776295838490364646492946276067822235612765318392568059265490859216804329658030838902233171251032943498052088371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9a7751b7733fbdd3
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1637566060734 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (76592357547452618971806328793551312367604313045926888046571958588858907072512630643142429813275457540015383746953600866846759147397258255911818774991710273041481828027853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11133638190905602025365107756981137842224518424407061618520483957987375975493858941097815040261853436761308562130579053802761502984379625432551380478695106028751896444928 rfl
  have hInt13 : (76592357547452618971806328793551312367604313045926888046571958588858907072512630643142429813275457540015383746953600866846759147397258255911818774991710273041481828027853 : Int) * 1099511627776 < ((1637566060734 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40292798727579927597522772367739566612155587938598607132272924132097147901127431978516059579164887899337216370391025089127690269165943871389150462874904893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS002G031082E0AtanPositive.lo) = N3.frac (1637566060734) 1099511627776 := root129_rdn_cert (1637566060734 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1637566060736 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (76592357547499447482119678325907965631978132170264722137184776295838490364646492946276067822235612765318392568059265490859216804329658030838902233171251032943498052088371 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11195692873376220546789439727542368146335311173325271238804497800178729507183240914007885319378363825038878471885309786890157054887620939800932117130943887170034410192895 rfl
  have hInt17 : (76592357547499447482119678325907965631978132170264722137184776295838490364646492946276067822235612765318392568059265490859216804329658030838902233171251032943498052088371 : Int) * 1099511627776 ≤ (1637566060736 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40230744045109309076098440397178336308044795189680397511988910289905794369438050005605989300048377511059646460636294356040294717262702557020769726222656112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS002G031082E0AtanPositive.hi) = N3.frac (1637566060736) 1099511627776 := root129_rup_cert (1637566060736 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G031082E0AtanValue.lo = N3.frac (818783030367) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G031082E0AtanValue.hi = N3.frac (25586969699) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1637566060734 : Int) * 549755813888 = (818783030367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G031082E0AtanPositive.lo) = q11EdgeS002G031082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1637566060736 : Int) * 17179869184 = (25586969699 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G031082E0AtanPositive.hi) = q11EdgeS002G031082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G031082E0 : EV := ⟨⟨((-6260837043 : Rat) / 549755813888), ((-3130418433 : Rat) / 274877906944)⟩, ⟨((480305337701 : Rat) / 549755813888), ((1921221351099 : Rat) / 2199023255552)⟩, ⟨((818783030367 : Rat) / 549755813888), ((25586969699 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS002G031082E0AtU_exact : edge q11EdgeS002G031082E0U q11EdgeS002G031082Y = q11EdgeS002G031082E0 := by
  refine q11Edge082_exact q11EdgeS002G031082E0U q11EdgeS002G031082Y q11EdgeS002G031082E0LogArgument q11EdgeS002G031082E0AtanArgument q11EdgeS002G031082E0LogValue q11EdgeS002G031082E0AtanValue q11EdgeS002G031082E0
    q11EdgeS002G031082E0LogArgument_exact q11EdgeS002G031082E0AtanArgument_exact q11EdgeS002G031082E0LogValue_exact q11EdgeS002G031082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082E0U = N3.frac (19242368984993591369) (8058795039989405000) := rfl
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
  have hInt18 : (0 : Int) * 8058795039989405000 ≤ (19242368984993591369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19242368984993591369 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G031082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1611759007997881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1611759007997880 rfl
  have hInt22 : (0 : Int) * 1611759007997881 ≤ (314109315600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314109315600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G031082E0LogValue.lo = N3.frac (480305337701) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G031082E0LogValue.hi = N3.frac (1921221351099) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (480305337701 : Int) * (549755813888 : Int) = (480305337701 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E0LogValue.lo) = N3.frac (480305337701) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1921221351099 : Int) * (2199023255552 : Int) = (1921221351099 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E0LogValue.hi) = N3.frac (1921221351099) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G031082E0AtanValue.lo = N3.frac (818783030367) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G031082E0AtanValue.hi = N3.frac (25586969699) (17179869184) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((480305337701 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-69450476187 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E0LogValue.lo) - (1 : Rat)) = N3.frac (-69450476187) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4430369426165952852671856640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19242368984993591369 : Int) * (-69450476187 : Int) * (4430369426165952852671856640000 : Int) = (-1336391688973764777720343230003 : Int) * 8058795039989405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E0LogValue.lo) - (1 : Rat))) = N3.frac (-1336391688973764777720343230003) (4430369426165952852671856640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (187093303469845981954048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (314109315600000 : Int) * (818783030367 : Int) * (187093303469845981954048 : Int) = (54304767165006838434375 : Int) * 1611759007997881 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G031082Y * q11EdgeS002G031082E0AtanValue.lo) = N3.frac (54304767165006838434375) (187093303469845981954048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4430369426165952852671856640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (187093303469845981954048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4430369426165952852671856640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1336391688973764777720343230003 : Int) * 187093303469845981954048 + (54304767165006838434375 : Int) * 4430369426165952852671856640000) * (4430369426165952852671856640000 : Int) = (-50454802506402843594343230003 : Int) * 4430369426165952852671856640000 * 187093303469845981954048 := rfl
  have hBridge57 : ((q11EdgeS002G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082E0AtanValue.lo)) = N3.frac (-50454802506402843594343230003) (4430369426165952852671856640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1921221351099 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-277801904453 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E0LogValue.hi) - (1 : Rat)) = N3.frac (-277801904453) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19242368984993591369 : Int) * (-277801904453 : Int) * (17721477704663811410687426560000 : Int) = (-5345566750218560260308263466157 : Int) * 8058795039989405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E0LogValue.hi) - (1 : Rat))) = N3.frac (-5345566750218560260308263466157) (17721477704663811410687426560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (216326632137009416634368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (314109315600000 : Int) * (25586969699 : Int) * (216326632137009416634368 : Int) = (62789887034615843784375 : Int) * 1611759007997881 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS002G031082Y * q11EdgeS002G031082E0AtanValue.hi) = N3.frac (62789887034615843784375) (216326632137009416634368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (216326632137009416634368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5345566750218560260308263466157 : Int) * 216326632137009416634368 + (62789887034615843784375 : Int) * 17721477704663811410687426560000) * (17721477704663811410687426560000 : Int) = (-201819204342830337492263466157 : Int) * 17721477704663811410687426560000 * 216326632137009416634368 := rfl
  have hBridge77 : ((q11EdgeS002G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082E0AtanValue.hi)) = N3.frac (-201819204342830337492263466157) (17721477704663811410687426560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4430369426165952852671856640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-12521674086 : Int) * 4430369426165952852671856640000 ≤ (-50454802506402843594343230003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2097306947987503704350939676672 rfl
  have hInt80 : (-50454802506402843594343230003 : Int) * 1099511627776 < ((-12521674086 : Int)+1) * 4430369426165952852671856640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2333062478178449148320916963327 rfl
  have hBridge81 : (rdn ((q11EdgeS002G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082E0AtanValue.lo))) = N3.frac (-12521674086) 1099511627776 := root129_rdn_cert (-12521674086 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17721477704663811410687426560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-12521673732 : Int)-1) * 17721477704663811410687426560000 < (-201819204342830337492263466157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 991426205756379148779591303167 rfl
  have hInt84 : (-201819204342830337492263466157 : Int) * 1099511627776 ≤ (-12521673732 : Int) * 17721477704663811410687426560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16730051498907432261907835256832 rfl
  have hBridge85 : (rup ((q11EdgeS002G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082E0AtanValue.hi))) = N3.frac (-12521673732) 1099511627776 := root129_rup_cert (-12521673732 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G031082E0.g.lo = N3.frac (-6260837043) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-12521674086 : Int) * 549755813888 = (-6260837043 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082E0AtanValue.lo))) = q11EdgeS002G031082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G031082E0.g.hi = N3.frac (-3130418433) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-12521673732 : Int) * 274877906944 = (-3130418433 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082E0AtanValue.hi))) = q11EdgeS002G031082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G031082E0.l.lo = N3.frac (480305337701) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (480305337701 : Int) * 549755813888 = (480305337701 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E0LogValue.lo) = q11EdgeS002G031082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G031082E0.l.hi = N3.frac (1921221351099) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1921221351099 : Int) * 2199023255552 = (1921221351099 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082E0LogValue.hi) = q11EdgeS002G031082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G031082E0.a.lo = N3.frac (818783030367) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (818783030367 : Int) * 549755813888 = (818783030367 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G031082E0AtanValue.lo = q11EdgeS002G031082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G031082E0.a.hi = N3.frac (25586969699) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (25586969699 : Int) * 17179869184 = (25586969699 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS002G031082E0AtanValue.hi = q11EdgeS002G031082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G031082E0_exact : edge (q11EdgeS002G031082X) q11EdgeS002G031082Y = q11EdgeS002G031082E0 := by
  rw [q11EdgeS002G031082E0U_exact]
  exact q11EdgeS002G031082E0AtU_exact

end Li2Lean.P0.Q11Data
end
