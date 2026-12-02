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
def q11EdgeS002G031082F00U : Rat := ((23271766504988293869 : Rat) / 8058795039989405000)
def q11EdgeS002G031082F00LogArgument : Rat := ((544041732816362580414382252723502989161 : Rat) / 64944177496557835733102512254025000000)
def q11EdgeS002G031082F00AtanArgument : Rat := ((7757255501662764623 : Rat) / 523515526000000000)
theorem q11EdgeS002G031082F00U_exact : q11EdgeS002G031082X + frequencyEdge 0 = q11EdgeS002G031082F00U := by
  have hBridge1 : q11EdgeS002G031082X = N3.frac (19242368984993591369) (8058795039989405000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19242368984993591369 : Int) * 2 + (1 : Int) * 8058795039989405000) * (8058795039989405000 : Int) = (23271766504988293869 : Int) * 8058795039989405000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G031082X + frequencyEdge 0) = N3.frac (23271766504988293869) (8058795039989405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G031082F00U = N3.frac (23271766504988293869) (8058795039989405000) := rfl
  have hInt9 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23271766504988293869 : Int) * 8058795039989405000 = (23271766504988293869 : Int) * 8058795039989405000 := rfl
  have hBridge12 : (q11EdgeS002G031082X + frequencyEdge 0) = q11EdgeS002G031082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G031082F00LogArgument_exact : q11EdgeS002G031082F00U ^ 2 + q11EdgeS002G031082Y ^ 2 = q11EdgeS002G031082F00LogArgument := by
  have hBridge1 : q11EdgeS002G031082F00U = N3.frac (23271766504988293869) (8058795039989405000) := rfl
  have hInt2 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23271766504988293869 : Int) * (23271766504988293869 : Int) * (64944177496557835733102512254025000000 : Int) = (541575116262695070330382252723502989161 : Int) * 8058795039989405000 * 8058795039989405000 := rfl
  have hBridge6 : (q11EdgeS002G031082F00U * q11EdgeS002G031082F00U) = N3.frac (541575116262695070330382252723502989161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F00U ^ 2) = (q11EdgeS002G031082F00U * q11EdgeS002G031082F00U) := pow_two q11EdgeS002G031082F00U
  have hBridge8 : (q11EdgeS002G031082F00U ^ 2) = N3.frac (541575116262695070330382252723502989161) (64944177496557835733102512254025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((541575116262695070330382252723502989161 : Int) * 2597767099862313429324100490161 + (98664662146700403360000000000 : Int) * 64944177496557835733102512254025000000) * (64944177496557835733102512254025000000 : Int) = (544041732816362580414382252723502989161 : Int) * 64944177496557835733102512254025000000 * 2597767099862313429324100490161 := rfl
  have hBridge21 : ((q11EdgeS002G031082F00U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = N3.frac (544041732816362580414382252723502989161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G031082F00LogArgument = N3.frac (544041732816362580414382252723502989161) (64944177496557835733102512254025000000) := rfl
  have hInt23 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (544041732816362580414382252723502989161 : Int) * 64944177496557835733102512254025000000 = (544041732816362580414382252723502989161 : Int) * 64944177496557835733102512254025000000 := rfl
  have hBridge26 : ((q11EdgeS002G031082F00U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = q11EdgeS002G031082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G031082F00AtanArgument_exact : q11EdgeS002G031082F00U / q11EdgeS002G031082Y = q11EdgeS002G031082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G031082F00U = N3.frac (23271766504988293869) (8058795039989405000) := rfl
  have hBridge2 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (314109315600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23271766504988293869 : Int) * 1611759007997881 * (523515526000000000 : Int) = (7757255501662764623 : Int) * 8058795039989405000 * (314109315600000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G031082F00U / q11EdgeS002G031082Y) = N3.frac (7757255501662764623) (523515526000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G031082F00AtanArgument = N3.frac (7757255501662764623) (523515526000000000) := rfl
  have hInt10 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7757255501662764623 : Int) * 523515526000000000 = (7757255501662764623 : Int) * 523515526000000000 := rfl
  have hBridge13 : (q11EdgeS002G031082F00U / q11EdgeS002G031082Y) = q11EdgeS002G031082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G031082F00LogK : Int := 3
def q11EdgeS002G031082F00LogDown : Rat := ((1151335335755 : Rat) / 1099511627776)
def q11EdgeS002G031082F00LogUp : Rat := ((287833833939 : Rat) / 274877906944)
def q11EdgeS002G031082F00LogY : Rat := ((51823707979 : Rat) / 2250846963531)
theorem q11EdgeS002G031082F00LogK_exact : logRed q11EdgeS002G031082F00LogArgument = q11EdgeS002G031082F00LogK := by
  have hBridge1 : q11EdgeS002G031082F00LogArgument = N3.frac (544041732816362580414382252723502989161) (64944177496557835733102512254025000000) := rfl
  have hInt2 : (64944177496557835733102512254025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5655724055426643912554125089385019559 : Int) * 544041732816362580414382252723502989161 + (47378379926492732986563098209089824758 : Int) * 64944177496557835733102512254025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G031082F00LogArgument.num = (544041732816362580414382252723502989161 : Int) ∧ q11EdgeS002G031082F00LogArgument.den = (64944177496557835733102512254025000000 : Nat) := N3.canonical hInt2 (-5655724055426643912554125089385019559) (47378379926492732986563098209089824758) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 544041732816362580414382252723502989161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (544041732816362580414382252723502989161 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 544041732816362580414382252723502989161 = 128 := N3.log2 hInt5 hInt6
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
  have hInt21 : (544041732816362580414382252723502989161 : Int) * 1 * (519553419972462685864820098032200000000 : Int) = (544041732816362580414382252723502989161 : Int) * 64944177496557835733102512254025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G031082F00LogArgument / pow2z (3 : Int)) = N3.frac (544041732816362580414382252723502989161) (519553419972462685864820098032200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (544041732816362580414382252723502989161 : Int) * 3 ≤ (4 : Int) * 519553419972462685864820098032200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 446088481440763002216133633958291032517 rfl
  have hBridge42 : (q11EdgeS002G031082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (519553419972462685864820098032200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 519553419972462685864820098032199999999 rfl
  have hInt45 : (2 : Int) * 519553419972462685864820098032200000000 ≤ (544041732816362580414382252723502989161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 593018358504162369513506562106108967483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G031082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 125 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G031082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G031082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 544041732816362580414382252723502989161 : Int) - (Nat.log2 64944177496557835733102512254025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G031082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G031082F00LogDown_exact : rdn (q11EdgeS002G031082F00LogArgument / pow2z q11EdgeS002G031082F00LogK) = q11EdgeS002G031082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G031082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G031082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F00LogArgument = N3.frac (544041732816362580414382252723502989161) (64944177496557835733102512254025000000) := rfl
  have hInt10 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (519553419972462685864820098032200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (544041732816362580414382252723502989161 : Int) * 1 * (519553419972462685864820098032200000000 : Int) = (544041732816362580414382252723502989161 : Int) * 64944177496557835733102512254025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F00LogArgument / pow2z q11EdgeS002G031082F00LogK) = N3.frac (544041732816362580414382252723502989161) (519553419972462685864820098032200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (519553419972462685864820098032200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1151335335755 : Int) * 519553419972462685864820098032200000000 ≤ (544041732816362580414382252723502989161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 340648394451387182929579063901794535936 rfl
  have hInt18 : (544041732816362580414382252723502989161 : Int) * 1099511627776 < ((1151335335755 : Int)+1) * 519553419972462685864820098032200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178905025521075502935241034130405464063 rfl
  have hBridge19 : (rdn (q11EdgeS002G031082F00LogArgument / pow2z q11EdgeS002G031082F00LogK)) = N3.frac (1151335335755) 1099511627776 := root129_rdn_cert (1151335335755 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082F00LogDown = N3.frac (1151335335755) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1151335335755 : Int) * 1099511627776 = (1151335335755 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G031082F00LogArgument / pow2z q11EdgeS002G031082F00LogK)) = q11EdgeS002G031082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082F00LogUp_exact : rup (q11EdgeS002G031082F00LogArgument / pow2z q11EdgeS002G031082F00LogK) = q11EdgeS002G031082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G031082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G031082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F00LogArgument = N3.frac (544041732816362580414382252723502989161) (64944177496557835733102512254025000000) := rfl
  have hInt10 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (519553419972462685864820098032200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (544041732816362580414382252723502989161 : Int) * 1 * (519553419972462685864820098032200000000 : Int) = (544041732816362580414382252723502989161 : Int) * 64944177496557835733102512254025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F00LogArgument / pow2z q11EdgeS002G031082F00LogK) = N3.frac (544041732816362580414382252723502989161) (519553419972462685864820098032200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (519553419972462685864820098032200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1151335335756 : Int)-1) * 519553419972462685864820098032200000000 < (544041732816362580414382252723502989161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340648394451387182929579063901794535935 rfl
  have hInt18 : (544041732816362580414382252723502989161 : Int) * 1099511627776 ≤ (1151335335756 : Int) * 519553419972462685864820098032200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178905025521075502935241034130405464064 rfl
  have hBridge19 : (rup (q11EdgeS002G031082F00LogArgument / pow2z q11EdgeS002G031082F00LogK)) = N3.frac (1151335335756) 1099511627776 := root129_rup_cert (1151335335756 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082F00LogUp = N3.frac (287833833939) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1151335335756 : Int) * 274877906944 = (287833833939 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G031082F00LogArgument / pow2z q11EdgeS002G031082F00LogK)) = q11EdgeS002G031082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082F00LogY_exact : logCoordinate q11EdgeS002G031082F00LogDown = q11EdgeS002G031082F00LogY := by
  have hBridge1 : q11EdgeS002G031082F00LogDown = N3.frac (1151335335755) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1151335335755 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (51823707979 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G031082F00LogDown - (1 : Rat)) = N3.frac (51823707979) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1151335335755 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2250846963531 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G031082F00LogDown + (1 : Rat)) = N3.frac (2250846963531) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51823707979 : Int) * 1099511627776 * (2250846963531 : Int) = (51823707979 : Int) * 1099511627776 * (2250846963531 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G031082F00LogDown - (1 : Rat)) / (q11EdgeS002G031082F00LogDown + (1 : Rat))) = N3.frac (51823707979) (2250846963531) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G031082F00LogDown = ((q11EdgeS002G031082F00LogDown - (1 : Rat)) / (q11EdgeS002G031082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G031082F00LogDown = N3.frac (51823707979) (2250846963531) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G031082F00LogY = N3.frac (51823707979) (2250846963531) := rfl
  have hInt23 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51823707979 : Int) * 2250846963531 = (51823707979 : Int) * 2250846963531 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G031082F00LogDown = q11EdgeS002G031082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G031082F00LogH0 : Rat := ((1285278281112259486558425855437725276823179419509078357560878698281403669619616735217084067912576994351437189434242018369836332 : Rat) / 1285051136546828516938965794577768691847990853117859602830988149716104635108288606362467411274189461154904970248279113876583385)
def q11EdgeS002G031082F00LogH1 : Rat := ((84575657666698359541688335572916785062515003948608566570482465489097814561484279556061944200190199467 : Rat) / 253646266365658596236878738338604115008989248920567237945791169887913522984874839463369521979105794785)
def q11EdgeS002G031082F00LogH2 : Rat := ((10016846426386992875376684303628074719749684367734139750992651844991080727392 : Rat) / 50065267141136954323767112193058593505093985151548598007496369519543636102185)
def q11EdgeS002G031082F00LogH3 : Rat := ((282459158349890500615190371967975465242144796098951 : Rat) / 1976398872199420777145678295058528318298898096189117)
def q11EdgeS002G031082F00LogH4 : Rat := ((6194844872886909477583060 : Rat) / 55729432585603951283867571)
def q11EdgeS002G031082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082F00LogP1 : Rat := ((2685696708692668264441 : Rat) / 5066312053236722843987961)
def q11EdgeS002G031082F00LogP2 : Rat := ((7212966811082631019570323645019707105042481 : Rat) / 25667517820771698404489328507253614523362312937521)
def q11EdgeS002G031082F00LogP3 : Rat := ((19371841224434073247741842140489754351881266915544479793846718121 : Rat) / 130039654912044037204589901800152190922322039354671683136354206544269184681)
def q11EdgeS002G031082F00LogP4 : Rat := ((52026890217779539324446499749506616788445426802607147367597117657515645380056814635361 : Rat) / 658821471079632717498386333347023675348024023170304514144912129578996163597077505099661096049625441)
def q11EdgeS002G031082F00LogP5 : Rat := ((139728447821405287584834302323997611917393504698315148548231841424133857584059433444363231719038352137498201 : Rat) / 3337795159861892251789521544357840758046729488617817150210358830431440610670879497045369899413479119882870052592932763315801)
def q11EdgeS002G031082F00LogP6 : Rat := ((375268232424683414245870384558084796469731822220697144762345568975337183443397582582288145615363313710643898094219789482429770641 : Rat) / 16910311849643498893520321884418905086107168513486386983219003156626092195924419070407078638251909737082639996658570232013397597119181965320485071761)
theorem q11EdgeS002G031082F00LogH6_exact : hsum (q11EdgeS002G031082F00LogY ^ 2) 6 0 = q11EdgeS002G031082F00LogH6 := by
  have hBridge1 : q11EdgeS002G031082F00LogY = N3.frac (51823707979) (2250846963531) := rfl
  have hInt2 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51823707979 : Int) * (51823707979 : Int) * (5066312053236722843987961 : Int) = (2685696708692668264441 : Int) * 2250846963531 * 2250846963531 := rfl
  have hBridge6 : (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) = N3.frac (2685696708692668264441) (5066312053236722843987961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F00LogY ^ 2) = (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) := pow_two q11EdgeS002G031082F00LogY
  have hBridge8 : (q11EdgeS002G031082F00LogY ^ 2) = N3.frac (2685696708692668264441) (5066312053236722843987961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G031082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G031082F00LogH5_exact : hsum (q11EdgeS002G031082F00LogY ^ 2) 5 1 = q11EdgeS002G031082F00LogH5 := by
  have hBridge1 : q11EdgeS002G031082F00LogY = N3.frac (51823707979) (2250846963531) := rfl
  have hInt2 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51823707979 : Int) * (51823707979 : Int) * (5066312053236722843987961 : Int) = (2685696708692668264441 : Int) * 2250846963531 * 2250846963531 := rfl
  have hBridge6 : (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) = N3.frac (2685696708692668264441) (5066312053236722843987961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F00LogY ^ 2) = (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) := pow_two q11EdgeS002G031082F00LogY
  have hBridge8 : (q11EdgeS002G031082F00LogY ^ 2) = N3.frac (2685696708692668264441) (5066312053236722843987961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2685696708692668264441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5066312053236722843987961 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G031082F00LogY ^ 2) * q11EdgeS002G031082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082F00LogY ^ 2) * q11EdgeS002G031082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082F00LogY ^ 2) * q11EdgeS002G031082F00LogH6)) = q11EdgeS002G031082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F00LogY ^ 2) 5 0 q11EdgeS002G031082F00LogH6 q11EdgeS002G031082F00LogH5 q11EdgeS002G031082F00LogH6_exact hBridge32
theorem q11EdgeS002G031082F00LogH4_exact : hsum (q11EdgeS002G031082F00LogY ^ 2) 4 2 = q11EdgeS002G031082F00LogH4 := by
  have hBridge1 : q11EdgeS002G031082F00LogY = N3.frac (51823707979) (2250846963531) := rfl
  have hInt2 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51823707979 : Int) * (51823707979 : Int) * (5066312053236722843987961 : Int) = (2685696708692668264441 : Int) * 2250846963531 * 2250846963531 := rfl
  have hBridge6 : (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) = N3.frac (2685696708692668264441) (5066312053236722843987961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F00LogY ^ 2) = (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) := pow_two q11EdgeS002G031082F00LogY
  have hBridge8 : (q11EdgeS002G031082F00LogY ^ 2) = N3.frac (2685696708692668264441) (5066312053236722843987961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F00LogH4 = N3.frac (6194844872886909477583060) (55729432585603951283867571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55729432585603951283867571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2685696708692668264441 : Int) * (1 : Int) * (55729432585603951283867571 : Int) = (2685696708692668264441 : Int) * 5066312053236722843987961 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G031082F00LogY ^ 2) * q11EdgeS002G031082F00LogH5) = N3.frac (2685696708692668264441) (55729432585603951283867571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55729432585603951283867571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55729432585603951283867571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55729432585603951283867571 + (2685696708692668264441 : Int) * 9) * (55729432585603951283867571 : Int) = (6194844872886909477583060 : Int) * 9 * 55729432585603951283867571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082F00LogY ^ 2) * q11EdgeS002G031082F00LogH5)) = N3.frac (6194844872886909477583060) (55729432585603951283867571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55729432585603951283867571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55729432585603951283867571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6194844872886909477583060 : Int) * 55729432585603951283867571 = (6194844872886909477583060 : Int) * 55729432585603951283867571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082F00LogY ^ 2) * q11EdgeS002G031082F00LogH5)) = q11EdgeS002G031082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F00LogY ^ 2) 4 1 q11EdgeS002G031082F00LogH5 q11EdgeS002G031082F00LogH4 q11EdgeS002G031082F00LogH5_exact hBridge32
theorem q11EdgeS002G031082F00LogH3_exact : hsum (q11EdgeS002G031082F00LogY ^ 2) 3 3 = q11EdgeS002G031082F00LogH3 := by
  have hBridge1 : q11EdgeS002G031082F00LogY = N3.frac (51823707979) (2250846963531) := rfl
  have hInt2 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51823707979 : Int) * (51823707979 : Int) * (5066312053236722843987961 : Int) = (2685696708692668264441 : Int) * 2250846963531 * 2250846963531 := rfl
  have hBridge6 : (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) = N3.frac (2685696708692668264441) (5066312053236722843987961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F00LogY ^ 2) = (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) := pow_two q11EdgeS002G031082F00LogY
  have hBridge8 : (q11EdgeS002G031082F00LogY ^ 2) = N3.frac (2685696708692668264441) (5066312053236722843987961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F00LogH3 = N3.frac (282459158349890500615190371967975465242144796098951) (1976398872199420777145678295058528318298898096189117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F00LogH4 = N3.frac (6194844872886909477583060) (55729432585603951283867571) := rfl
  have hInt19 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55729432585603951283867571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (282342696028488682449382613579789759756985442312731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2685696708692668264441 : Int) * (6194844872886909477583060 : Int) * (282342696028488682449382613579789759756985442312731 : Int) = (16637474485974023686822626883672212165621969460 : Int) * 5066312053236722843987961 * 55729432585603951283867571 := rfl
  have hBridge23 : ((q11EdgeS002G031082F00LogY ^ 2) * q11EdgeS002G031082F00LogH4) = N3.frac (16637474485974023686822626883672212165621969460) (282342696028488682449382613579789759756985442312731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (282342696028488682449382613579789759756985442312731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1976398872199420777145678295058528318298898096189117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 282342696028488682449382613579789759756985442312731 + (16637474485974023686822626883672212165621969460 : Int) * 7) * (1976398872199420777145678295058528318298898096189117 : Int) = (282459158349890500615190371967975465242144796098951 : Int) * 7 * 282342696028488682449382613579789759756985442312731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082F00LogY ^ 2) * q11EdgeS002G031082F00LogH4)) = N3.frac (282459158349890500615190371967975465242144796098951) (1976398872199420777145678295058528318298898096189117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1976398872199420777145678295058528318298898096189117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1976398872199420777145678295058528318298898096189117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (282459158349890500615190371967975465242144796098951 : Int) * 1976398872199420777145678295058528318298898096189117 = (282459158349890500615190371967975465242144796098951 : Int) * 1976398872199420777145678295058528318298898096189117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082F00LogY ^ 2) * q11EdgeS002G031082F00LogH4)) = q11EdgeS002G031082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F00LogY ^ 2) 3 2 q11EdgeS002G031082F00LogH4 q11EdgeS002G031082F00LogH3 q11EdgeS002G031082F00LogH4_exact hBridge32
theorem q11EdgeS002G031082F00LogH2_exact : hsum (q11EdgeS002G031082F00LogY ^ 2) 2 4 = q11EdgeS002G031082F00LogH2 := by
  have hBridge1 : q11EdgeS002G031082F00LogY = N3.frac (51823707979) (2250846963531) := rfl
  have hInt2 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51823707979 : Int) * (51823707979 : Int) * (5066312053236722843987961 : Int) = (2685696708692668264441 : Int) * 2250846963531 * 2250846963531 := rfl
  have hBridge6 : (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) = N3.frac (2685696708692668264441) (5066312053236722843987961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F00LogY ^ 2) = (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) := pow_two q11EdgeS002G031082F00LogY
  have hBridge8 : (q11EdgeS002G031082F00LogY ^ 2) = N3.frac (2685696708692668264441) (5066312053236722843987961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F00LogH2 = N3.frac (10016846426386992875376684303628074719749684367734139750992651844991080727392) (50065267141136954323767112193058593505093985151548598007496369519543636102185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F00LogH3 = N3.frac (282459158349890500615190371967975465242144796098951) (1976398872199420777145678295058528318298898096189117) := rfl
  have hInt19 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1976398872199420777145678295058528318298898096189117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10013053428227390864753422438611718701018797030309719601499273903908727220437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2685696708692668264441 : Int) * (282459158349890500615190371967975465242144796098951 : Int) * (10013053428227390864753422438611718701018797030309719601499273903908727220437 : Int) = (758599631920402124652373003271203746177467484884029898675588216470701391 : Int) * 5066312053236722843987961 * 1976398872199420777145678295058528318298898096189117 := rfl
  have hBridge23 : ((q11EdgeS002G031082F00LogY ^ 2) * q11EdgeS002G031082F00LogH3) = N3.frac (758599631920402124652373003271203746177467484884029898675588216470701391) (10013053428227390864753422438611718701018797030309719601499273903908727220437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10013053428227390864753422438611718701018797030309719601499273903908727220437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50065267141136954323767112193058593505093985151548598007496369519543636102185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10013053428227390864753422438611718701018797030309719601499273903908727220437 + (758599631920402124652373003271203746177467484884029898675588216470701391 : Int) * 5) * (50065267141136954323767112193058593505093985151548598007496369519543636102185 : Int) = (10016846426386992875376684303628074719749684367734139750992651844991080727392 : Int) * 5 * 10013053428227390864753422438611718701018797030309719601499273903908727220437 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082F00LogY ^ 2) * q11EdgeS002G031082F00LogH3)) = N3.frac (10016846426386992875376684303628074719749684367734139750992651844991080727392) (50065267141136954323767112193058593505093985151548598007496369519543636102185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50065267141136954323767112193058593505093985151548598007496369519543636102185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50065267141136954323767112193058593505093985151548598007496369519543636102185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10016846426386992875376684303628074719749684367734139750992651844991080727392 : Int) * 50065267141136954323767112193058593505093985151548598007496369519543636102185 = (10016846426386992875376684303628074719749684367734139750992651844991080727392 : Int) * 50065267141136954323767112193058593505093985151548598007496369519543636102185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082F00LogY ^ 2) * q11EdgeS002G031082F00LogH3)) = q11EdgeS002G031082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F00LogY ^ 2) 2 3 q11EdgeS002G031082F00LogH3 q11EdgeS002G031082F00LogH2 q11EdgeS002G031082F00LogH3_exact hBridge32
theorem q11EdgeS002G031082F00LogH1_exact : hsum (q11EdgeS002G031082F00LogY ^ 2) 1 5 = q11EdgeS002G031082F00LogH1 := by
  have hBridge1 : q11EdgeS002G031082F00LogY = N3.frac (51823707979) (2250846963531) := rfl
  have hInt2 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51823707979 : Int) * (51823707979 : Int) * (5066312053236722843987961 : Int) = (2685696708692668264441 : Int) * 2250846963531 * 2250846963531 := rfl
  have hBridge6 : (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) = N3.frac (2685696708692668264441) (5066312053236722843987961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F00LogY ^ 2) = (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) := pow_two q11EdgeS002G031082F00LogY
  have hBridge8 : (q11EdgeS002G031082F00LogY ^ 2) = N3.frac (2685696708692668264441) (5066312053236722843987961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F00LogH1 = N3.frac (84575657666698359541688335572916785062515003948608566570482465489097814561484279556061944200190199467) (253646266365658596236878738338604115008989248920567237945791169887913522984874839463369521979105794785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F00LogH2 = N3.frac (10016846426386992875376684303628074719749684367734139750992651844991080727392) (50065267141136954323767112193058593505093985151548598007496369519543636102185) := rfl
  have hInt19 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50065267141136954323767112193058593505093985151548598007496369519543636102185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (253646266365658596236878738338604115008989248920567237945791169887913522984874839463369521979105794785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2685696708692668264441 : Int) * (10016846426386992875376684303628074719749684367734139750992651844991080727392 : Int) * (253646266365658596236878738338604115008989248920567237945791169887913522984874839463369521979105794785 : Int) = (26902211478827462728756126715413392851920975086153921885408859793306899859333068272103540488267872 : Int) * 5066312053236722843987961 * 50065267141136954323767112193058593505093985151548598007496369519543636102185 := rfl
  have hBridge23 : ((q11EdgeS002G031082F00LogY ^ 2) * q11EdgeS002G031082F00LogH2) = N3.frac (26902211478827462728756126715413392851920975086153921885408859793306899859333068272103540488267872) (253646266365658596236878738338604115008989248920567237945791169887913522984874839463369521979105794785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (253646266365658596236878738338604115008989248920567237945791169887913522984874839463369521979105794785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (253646266365658596236878738338604115008989248920567237945791169887913522984874839463369521979105794785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 253646266365658596236878738338604115008989248920567237945791169887913522984874839463369521979105794785 + (26902211478827462728756126715413392851920975086153921885408859793306899859333068272103540488267872 : Int) * 3) * (253646266365658596236878738338604115008989248920567237945791169887913522984874839463369521979105794785 : Int) = (84575657666698359541688335572916785062515003948608566570482465489097814561484279556061944200190199467 : Int) * 3 * 253646266365658596236878738338604115008989248920567237945791169887913522984874839463369521979105794785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082F00LogY ^ 2) * q11EdgeS002G031082F00LogH2)) = N3.frac (84575657666698359541688335572916785062515003948608566570482465489097814561484279556061944200190199467) (253646266365658596236878738338604115008989248920567237945791169887913522984874839463369521979105794785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (253646266365658596236878738338604115008989248920567237945791169887913522984874839463369521979105794785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (253646266365658596236878738338604115008989248920567237945791169887913522984874839463369521979105794785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84575657666698359541688335572916785062515003948608566570482465489097814561484279556061944200190199467 : Int) * 253646266365658596236878738338604115008989248920567237945791169887913522984874839463369521979105794785 = (84575657666698359541688335572916785062515003948608566570482465489097814561484279556061944200190199467 : Int) * 253646266365658596236878738338604115008989248920567237945791169887913522984874839463369521979105794785 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082F00LogY ^ 2) * q11EdgeS002G031082F00LogH2)) = q11EdgeS002G031082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F00LogY ^ 2) 1 4 q11EdgeS002G031082F00LogH2 q11EdgeS002G031082F00LogH1 q11EdgeS002G031082F00LogH2_exact hBridge32
theorem q11EdgeS002G031082F00LogH0_exact : hsum (q11EdgeS002G031082F00LogY ^ 2) 0 6 = q11EdgeS002G031082F00LogH0 := by
  have hBridge1 : q11EdgeS002G031082F00LogY = N3.frac (51823707979) (2250846963531) := rfl
  have hInt2 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51823707979 : Int) * (51823707979 : Int) * (5066312053236722843987961 : Int) = (2685696708692668264441 : Int) * 2250846963531 * 2250846963531 := rfl
  have hBridge6 : (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) = N3.frac (2685696708692668264441) (5066312053236722843987961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F00LogY ^ 2) = (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) := pow_two q11EdgeS002G031082F00LogY
  have hBridge8 : (q11EdgeS002G031082F00LogY ^ 2) = N3.frac (2685696708692668264441) (5066312053236722843987961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F00LogH0 = N3.frac (1285278281112259486558425855437725276823179419509078357560878698281403669619616735217084067912576994351437189434242018369836332) (1285051136546828516938965794577768691847990853117859602830988149716104635108288606362467411274189461154904970248279113876583385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F00LogH1 = N3.frac (84575657666698359541688335572916785062515003948608566570482465489097814561484279556061944200190199467) (253646266365658596236878738338604115008989248920567237945791169887913522984874839463369521979105794785) := rfl
  have hInt19 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (253646266365658596236878738338604115008989248920567237945791169887913522984874839463369521979105794785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1285051136546828516938965794577768691847990853117859602830988149716104635108288606362467411274189461154904970248279113876583385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2685696708692668264441 : Int) * (84575657666698359541688335572916785062515003948608566570482465489097814561484279556061944200190199467 : Int) * (1285051136546828516938965794577768691847990853117859602830988149716104635108288606362467411274189461154904970248279113876583385 : Int) = (227144565430969619460060859956584975188566391218754729890548565299034511328128854616656638387533196532219185962904493252947 : Int) * 5066312053236722843987961 * 253646266365658596236878738338604115008989248920567237945791169887913522984874839463369521979105794785 := rfl
  have hBridge23 : ((q11EdgeS002G031082F00LogY ^ 2) * q11EdgeS002G031082F00LogH1) = N3.frac (227144565430969619460060859956584975188566391218754729890548565299034511328128854616656638387533196532219185962904493252947) (1285051136546828516938965794577768691847990853117859602830988149716104635108288606362467411274189461154904970248279113876583385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1285051136546828516938965794577768691847990853117859602830988149716104635108288606362467411274189461154904970248279113876583385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1285051136546828516938965794577768691847990853117859602830988149716104635108288606362467411274189461154904970248279113876583385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1285051136546828516938965794577768691847990853117859602830988149716104635108288606362467411274189461154904970248279113876583385 + (227144565430969619460060859956584975188566391218754729890548565299034511328128854616656638387533196532219185962904493252947 : Int) * 1) * (1285051136546828516938965794577768691847990853117859602830988149716104635108288606362467411274189461154904970248279113876583385 : Int) = (1285278281112259486558425855437725276823179419509078357560878698281403669619616735217084067912576994351437189434242018369836332 : Int) * 1 * 1285051136546828516938965794577768691847990853117859602830988149716104635108288606362467411274189461154904970248279113876583385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082F00LogY ^ 2) * q11EdgeS002G031082F00LogH1)) = N3.frac (1285278281112259486558425855437725276823179419509078357560878698281403669619616735217084067912576994351437189434242018369836332) (1285051136546828516938965794577768691847990853117859602830988149716104635108288606362467411274189461154904970248279113876583385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1285051136546828516938965794577768691847990853117859602830988149716104635108288606362467411274189461154904970248279113876583385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1285051136546828516938965794577768691847990853117859602830988149716104635108288606362467411274189461154904970248279113876583385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1285278281112259486558425855437725276823179419509078357560878698281403669619616735217084067912576994351437189434242018369836332 : Int) * 1285051136546828516938965794577768691847990853117859602830988149716104635108288606362467411274189461154904970248279113876583385 = (1285278281112259486558425855437725276823179419509078357560878698281403669619616735217084067912576994351437189434242018369836332 : Int) * 1285051136546828516938965794577768691847990853117859602830988149716104635108288606362467411274189461154904970248279113876583385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082F00LogY ^ 2) * q11EdgeS002G031082F00LogH1)) = q11EdgeS002G031082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F00LogY ^ 2) 0 5 q11EdgeS002G031082F00LogH1 q11EdgeS002G031082F00LogH0 q11EdgeS002G031082F00LogH1_exact hBridge32
theorem q11EdgeS002G031082F00LogP0_exact : (q11EdgeS002G031082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G031082F00LogP0 := by
  have hBridge1 : q11EdgeS002G031082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G031082F00LogP1_exact : (q11EdgeS002G031082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G031082F00LogP1 := by
  have hBridge1 : q11EdgeS002G031082F00LogP1 = N3.frac (2685696708692668264441) (5066312053236722843987961) := rfl
  have hBridge2 : q11EdgeS002G031082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082F00LogY = N3.frac (51823707979) (2250846963531) := rfl
  have hInt4 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51823707979 : Int) * (51823707979 : Int) * (5066312053236722843987961 : Int) = (2685696708692668264441 : Int) * 2250846963531 * 2250846963531 := rfl
  have hBridge8 : (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) = N3.frac (2685696708692668264441) (5066312053236722843987961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F00LogY ^ 2) = (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) := pow_two q11EdgeS002G031082F00LogY
  have hBridge10 : (q11EdgeS002G031082F00LogY ^ 2) = N3.frac (2685696708692668264441) (5066312053236722843987961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2685696708692668264441 : Int) * (5066312053236722843987961 : Int) = (2685696708692668264441 : Int) * 1 * 5066312053236722843987961 := rfl
  have hBridge15 : (q11EdgeS002G031082F00LogP0 * (q11EdgeS002G031082F00LogY ^ 2)) = N3.frac (2685696708692668264441) (5066312053236722843987961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2685696708692668264441 : Int) * 5066312053236722843987961 = (2685696708692668264441 : Int) * 5066312053236722843987961 := rfl
  have hBridge19 : (q11EdgeS002G031082F00LogP0 * (q11EdgeS002G031082F00LogY ^ 2)) = q11EdgeS002G031082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F00LogY ^ 2) 0 q11EdgeS002G031082F00LogP0 q11EdgeS002G031082F00LogP1 q11EdgeS002G031082F00LogP0_exact hBridge19
theorem q11EdgeS002G031082F00LogP2_exact : (q11EdgeS002G031082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G031082F00LogP2 := by
  have hBridge1 : q11EdgeS002G031082F00LogP2 = N3.frac (7212966811082631019570323645019707105042481) (25667517820771698404489328507253614523362312937521) := rfl
  have hBridge2 : q11EdgeS002G031082F00LogP1 = N3.frac (2685696708692668264441) (5066312053236722843987961) := rfl
  have hBridge3 : q11EdgeS002G031082F00LogY = N3.frac (51823707979) (2250846963531) := rfl
  have hInt4 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51823707979 : Int) * (51823707979 : Int) * (5066312053236722843987961 : Int) = (2685696708692668264441 : Int) * 2250846963531 * 2250846963531 := rfl
  have hBridge8 : (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) = N3.frac (2685696708692668264441) (5066312053236722843987961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F00LogY ^ 2) = (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) := pow_two q11EdgeS002G031082F00LogY
  have hBridge10 : (q11EdgeS002G031082F00LogY ^ 2) = N3.frac (2685696708692668264441) (5066312053236722843987961) := hBridge9.trans hBridge8
  have hInt11 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25667517820771698404489328507253614523362312937521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2685696708692668264441 : Int) * (2685696708692668264441 : Int) * (25667517820771698404489328507253614523362312937521 : Int) = (7212966811082631019570323645019707105042481 : Int) * 5066312053236722843987961 * 5066312053236722843987961 := rfl
  have hBridge15 : (q11EdgeS002G031082F00LogP1 * (q11EdgeS002G031082F00LogY ^ 2)) = N3.frac (7212966811082631019570323645019707105042481) (25667517820771698404489328507253614523362312937521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25667517820771698404489328507253614523362312937521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25667517820771698404489328507253614523362312937521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7212966811082631019570323645019707105042481 : Int) * 25667517820771698404489328507253614523362312937521 = (7212966811082631019570323645019707105042481 : Int) * 25667517820771698404489328507253614523362312937521 := rfl
  have hBridge19 : (q11EdgeS002G031082F00LogP1 * (q11EdgeS002G031082F00LogY ^ 2)) = q11EdgeS002G031082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F00LogY ^ 2) 1 q11EdgeS002G031082F00LogP1 q11EdgeS002G031082F00LogP2 q11EdgeS002G031082F00LogP1_exact hBridge19
theorem q11EdgeS002G031082F00LogP3_exact : (q11EdgeS002G031082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G031082F00LogP3 := by
  have hBridge1 : q11EdgeS002G031082F00LogP3 = N3.frac (19371841224434073247741842140489754351881266915544479793846718121) (130039654912044037204589901800152190922322039354671683136354206544269184681) := rfl
  have hBridge2 : q11EdgeS002G031082F00LogP2 = N3.frac (7212966811082631019570323645019707105042481) (25667517820771698404489328507253614523362312937521) := rfl
  have hBridge3 : q11EdgeS002G031082F00LogY = N3.frac (51823707979) (2250846963531) := rfl
  have hInt4 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51823707979 : Int) * (51823707979 : Int) * (5066312053236722843987961 : Int) = (2685696708692668264441 : Int) * 2250846963531 * 2250846963531 := rfl
  have hBridge8 : (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) = N3.frac (2685696708692668264441) (5066312053236722843987961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F00LogY ^ 2) = (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) := pow_two q11EdgeS002G031082F00LogY
  have hBridge10 : (q11EdgeS002G031082F00LogY ^ 2) = N3.frac (2685696708692668264441) (5066312053236722843987961) := hBridge9.trans hBridge8
  have hInt11 : (25667517820771698404489328507253614523362312937521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (130039654912044037204589901800152190922322039354671683136354206544269184681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7212966811082631019570323645019707105042481 : Int) * (2685696708692668264441 : Int) * (130039654912044037204589901800152190922322039354671683136354206544269184681 : Int) = (19371841224434073247741842140489754351881266915544479793846718121 : Int) * 25667517820771698404489328507253614523362312937521 * 5066312053236722843987961 := rfl
  have hBridge15 : (q11EdgeS002G031082F00LogP2 * (q11EdgeS002G031082F00LogY ^ 2)) = N3.frac (19371841224434073247741842140489754351881266915544479793846718121) (130039654912044037204589901800152190922322039354671683136354206544269184681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (130039654912044037204589901800152190922322039354671683136354206544269184681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (130039654912044037204589901800152190922322039354671683136354206544269184681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19371841224434073247741842140489754351881266915544479793846718121 : Int) * 130039654912044037204589901800152190922322039354671683136354206544269184681 = (19371841224434073247741842140489754351881266915544479793846718121 : Int) * 130039654912044037204589901800152190922322039354671683136354206544269184681 := rfl
  have hBridge19 : (q11EdgeS002G031082F00LogP2 * (q11EdgeS002G031082F00LogY ^ 2)) = q11EdgeS002G031082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F00LogY ^ 2) 2 q11EdgeS002G031082F00LogP2 q11EdgeS002G031082F00LogP3 q11EdgeS002G031082F00LogP2_exact hBridge19
theorem q11EdgeS002G031082F00LogP4_exact : (q11EdgeS002G031082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G031082F00LogP4 := by
  have hBridge1 : q11EdgeS002G031082F00LogP4 = N3.frac (52026890217779539324446499749506616788445426802607147367597117657515645380056814635361) (658821471079632717498386333347023675348024023170304514144912129578996163597077505099661096049625441) := rfl
  have hBridge2 : q11EdgeS002G031082F00LogP3 = N3.frac (19371841224434073247741842140489754351881266915544479793846718121) (130039654912044037204589901800152190922322039354671683136354206544269184681) := rfl
  have hBridge3 : q11EdgeS002G031082F00LogY = N3.frac (51823707979) (2250846963531) := rfl
  have hInt4 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51823707979 : Int) * (51823707979 : Int) * (5066312053236722843987961 : Int) = (2685696708692668264441 : Int) * 2250846963531 * 2250846963531 := rfl
  have hBridge8 : (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) = N3.frac (2685696708692668264441) (5066312053236722843987961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F00LogY ^ 2) = (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) := pow_two q11EdgeS002G031082F00LogY
  have hBridge10 : (q11EdgeS002G031082F00LogY ^ 2) = N3.frac (2685696708692668264441) (5066312053236722843987961) := hBridge9.trans hBridge8
  have hInt11 : (130039654912044037204589901800152190922322039354671683136354206544269184681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (658821471079632717498386333347023675348024023170304514144912129578996163597077505099661096049625441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19371841224434073247741842140489754351881266915544479793846718121 : Int) * (2685696708692668264441 : Int) * (658821471079632717498386333347023675348024023170304514144912129578996163597077505099661096049625441 : Int) = (52026890217779539324446499749506616788445426802607147367597117657515645380056814635361 : Int) * 130039654912044037204589901800152190922322039354671683136354206544269184681 * 5066312053236722843987961 := rfl
  have hBridge15 : (q11EdgeS002G031082F00LogP3 * (q11EdgeS002G031082F00LogY ^ 2)) = N3.frac (52026890217779539324446499749506616788445426802607147367597117657515645380056814635361) (658821471079632717498386333347023675348024023170304514144912129578996163597077505099661096049625441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (658821471079632717498386333347023675348024023170304514144912129578996163597077505099661096049625441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (658821471079632717498386333347023675348024023170304514144912129578996163597077505099661096049625441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52026890217779539324446499749506616788445426802607147367597117657515645380056814635361 : Int) * 658821471079632717498386333347023675348024023170304514144912129578996163597077505099661096049625441 = (52026890217779539324446499749506616788445426802607147367597117657515645380056814635361 : Int) * 658821471079632717498386333347023675348024023170304514144912129578996163597077505099661096049625441 := rfl
  have hBridge19 : (q11EdgeS002G031082F00LogP3 * (q11EdgeS002G031082F00LogY ^ 2)) = q11EdgeS002G031082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F00LogY ^ 2) 3 q11EdgeS002G031082F00LogP3 q11EdgeS002G031082F00LogP4 q11EdgeS002G031082F00LogP3_exact hBridge19
theorem q11EdgeS002G031082F00LogP5_exact : (q11EdgeS002G031082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G031082F00LogP5 := by
  have hBridge1 : q11EdgeS002G031082F00LogP5 = N3.frac (139728447821405287584834302323997611917393504698315148548231841424133857584059433444363231719038352137498201) (3337795159861892251789521544357840758046729488617817150210358830431440610670879497045369899413479119882870052592932763315801) := rfl
  have hBridge2 : q11EdgeS002G031082F00LogP4 = N3.frac (52026890217779539324446499749506616788445426802607147367597117657515645380056814635361) (658821471079632717498386333347023675348024023170304514144912129578996163597077505099661096049625441) := rfl
  have hBridge3 : q11EdgeS002G031082F00LogY = N3.frac (51823707979) (2250846963531) := rfl
  have hInt4 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51823707979 : Int) * (51823707979 : Int) * (5066312053236722843987961 : Int) = (2685696708692668264441 : Int) * 2250846963531 * 2250846963531 := rfl
  have hBridge8 : (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) = N3.frac (2685696708692668264441) (5066312053236722843987961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F00LogY ^ 2) = (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) := pow_two q11EdgeS002G031082F00LogY
  have hBridge10 : (q11EdgeS002G031082F00LogY ^ 2) = N3.frac (2685696708692668264441) (5066312053236722843987961) := hBridge9.trans hBridge8
  have hInt11 : (658821471079632717498386333347023675348024023170304514144912129578996163597077505099661096049625441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3337795159861892251789521544357840758046729488617817150210358830431440610670879497045369899413479119882870052592932763315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52026890217779539324446499749506616788445426802607147367597117657515645380056814635361 : Int) * (2685696708692668264441 : Int) * (3337795159861892251789521544357840758046729488617817150210358830431440610670879497045369899413479119882870052592932763315801 : Int) = (139728447821405287584834302323997611917393504698315148548231841424133857584059433444363231719038352137498201 : Int) * 658821471079632717498386333347023675348024023170304514144912129578996163597077505099661096049625441 * 5066312053236722843987961 := rfl
  have hBridge15 : (q11EdgeS002G031082F00LogP4 * (q11EdgeS002G031082F00LogY ^ 2)) = N3.frac (139728447821405287584834302323997611917393504698315148548231841424133857584059433444363231719038352137498201) (3337795159861892251789521544357840758046729488617817150210358830431440610670879497045369899413479119882870052592932763315801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3337795159861892251789521544357840758046729488617817150210358830431440610670879497045369899413479119882870052592932763315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3337795159861892251789521544357840758046729488617817150210358830431440610670879497045369899413479119882870052592932763315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (139728447821405287584834302323997611917393504698315148548231841424133857584059433444363231719038352137498201 : Int) * 3337795159861892251789521544357840758046729488617817150210358830431440610670879497045369899413479119882870052592932763315801 = (139728447821405287584834302323997611917393504698315148548231841424133857584059433444363231719038352137498201 : Int) * 3337795159861892251789521544357840758046729488617817150210358830431440610670879497045369899413479119882870052592932763315801 := rfl
  have hBridge19 : (q11EdgeS002G031082F00LogP4 * (q11EdgeS002G031082F00LogY ^ 2)) = q11EdgeS002G031082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F00LogY ^ 2) 4 q11EdgeS002G031082F00LogP4 q11EdgeS002G031082F00LogP5 q11EdgeS002G031082F00LogP4_exact hBridge19
theorem q11EdgeS002G031082F00LogP6_exact : (q11EdgeS002G031082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G031082F00LogP6 := by
  have hBridge1 : q11EdgeS002G031082F00LogP6 = N3.frac (375268232424683414245870384558084796469731822220697144762345568975337183443397582582288145615363313710643898094219789482429770641) (16910311849643498893520321884418905086107168513486386983219003156626092195924419070407078638251909737082639996658570232013397597119181965320485071761) := rfl
  have hBridge2 : q11EdgeS002G031082F00LogP5 = N3.frac (139728447821405287584834302323997611917393504698315148548231841424133857584059433444363231719038352137498201) (3337795159861892251789521544357840758046729488617817150210358830431440610670879497045369899413479119882870052592932763315801) := rfl
  have hBridge3 : q11EdgeS002G031082F00LogY = N3.frac (51823707979) (2250846963531) := rfl
  have hInt4 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51823707979 : Int) * (51823707979 : Int) * (5066312053236722843987961 : Int) = (2685696708692668264441 : Int) * 2250846963531 * 2250846963531 := rfl
  have hBridge8 : (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) = N3.frac (2685696708692668264441) (5066312053236722843987961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F00LogY ^ 2) = (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) := pow_two q11EdgeS002G031082F00LogY
  have hBridge10 : (q11EdgeS002G031082F00LogY ^ 2) = N3.frac (2685696708692668264441) (5066312053236722843987961) := hBridge9.trans hBridge8
  have hInt11 : (3337795159861892251789521544357840758046729488617817150210358830431440610670879497045369899413479119882870052592932763315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16910311849643498893520321884418905086107168513486386983219003156626092195924419070407078638251909737082639996658570232013397597119181965320485071761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139728447821405287584834302323997611917393504698315148548231841424133857584059433444363231719038352137498201 : Int) * (2685696708692668264441 : Int) * (16910311849643498893520321884418905086107168513486386983219003156626092195924419070407078638251909737082639996658570232013397597119181965320485071761 : Int) = (375268232424683414245870384558084796469731822220697144762345568975337183443397582582288145615363313710643898094219789482429770641 : Int) * 3337795159861892251789521544357840758046729488617817150210358830431440610670879497045369899413479119882870052592932763315801 * 5066312053236722843987961 := rfl
  have hBridge15 : (q11EdgeS002G031082F00LogP5 * (q11EdgeS002G031082F00LogY ^ 2)) = N3.frac (375268232424683414245870384558084796469731822220697144762345568975337183443397582582288145615363313710643898094219789482429770641) (16910311849643498893520321884418905086107168513486386983219003156626092195924419070407078638251909737082639996658570232013397597119181965320485071761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16910311849643498893520321884418905086107168513486386983219003156626092195924419070407078638251909737082639996658570232013397597119181965320485071761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16910311849643498893520321884418905086107168513486386983219003156626092195924419070407078638251909737082639996658570232013397597119181965320485071761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (375268232424683414245870384558084796469731822220697144762345568975337183443397582582288145615363313710643898094219789482429770641 : Int) * 16910311849643498893520321884418905086107168513486386983219003156626092195924419070407078638251909737082639996658570232013397597119181965320485071761 = (375268232424683414245870384558084796469731822220697144762345568975337183443397582582288145615363313710643898094219789482429770641 : Int) * 16910311849643498893520321884418905086107168513486386983219003156626092195924419070407078638251909737082639996658570232013397597119181965320485071761 := rfl
  have hBridge19 : (q11EdgeS002G031082F00LogP5 * (q11EdgeS002G031082F00LogY ^ 2)) = q11EdgeS002G031082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F00LogY ^ 2) 5 q11EdgeS002G031082F00LogP5 q11EdgeS002G031082F00LogP6 q11EdgeS002G031082F00LogP5_exact hBridge19
def q11EdgeS002G031082F00LogPositive : QI := ⟨((1168504808957 : Rat) / 549755813888), ((2337009617915 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G031082F00LogPositive_exact : logPos q11EdgeS002G031082F00LogArgument q11EdgeS002G031082F00LogK = q11EdgeS002G031082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G031082F00LogArgument q11EdgeS002G031082F00LogK q11EdgeS002G031082F00LogDown q11EdgeS002G031082F00LogUp q11EdgeS002G031082F00LogY q11EdgeS002G031082F00LogH0 q11EdgeS002G031082F00LogP6 q11EdgeS002G031082F00LogPositive
    q11EdgeS002G031082F00LogDown_exact q11EdgeS002G031082F00LogUp_exact q11EdgeS002G031082F00LogY_exact q11EdgeS002G031082F00LogH0_exact q11EdgeS002G031082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F00LogDown = N3.frac (1151335335755) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G031082F00LogUp = N3.frac (287833833939) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G031082F00LogY = N3.frac (51823707979) (2250846963531) := rfl
  have hBridge7 : q11EdgeS002G031082F00LogH0 = N3.frac (1285278281112259486558425855437725276823179419509078357560878698281403669619616735217084067912576994351437189434242018369836332) (1285051136546828516938965794577768691847990853117859602830988149716104635108288606362467411274189461154904970248279113876583385) := rfl
  have hBridge8 : q11EdgeS002G031082F00LogP6 = N3.frac (375268232424683414245870384558084796469731822220697144762345568975337183443397582582288145615363313710643898094219789482429770641) (16910311849643498893520321884418905086107168513486386983219003156626092195924419070407078638251909737082639996658570232013397597119181965320485071761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1151335335755 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151335335754 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G031082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2250846963531 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2250846963530 rfl
  have hInt15 : (0 : Int) * 2250846963531 ≤ (51823707979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51823707979 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G031082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1285051136546828516938965794577768691847990853117859602830988149716104635108288606362467411274189461154904970248279113876583385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2892453448678489428140231157580843364283328244763396511098099328180738137622966147000963499831451504313718928710198938647275078411975532435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51823707979 : Int) * (1285278281112259486558425855437725276823179419509078357560878698281403669619616735217084067912576994351437189434242018369836332 : Int) * (2892453448678489428140231157580843364283328244763396511098099328180738137622966147000963499831451504313718928710198938647275078411975532435 : Int) = (66607886312112806948276337254127943966111387054961212341663924374377112940586011695791529907394794256622413404200662583209951691592493028 : Int) * 2250846963531 * 1285051136546828516938965794577768691847990853117859602830988149716104635108288606362467411274189461154904970248279113876583385 := rfl
  have hBridge21 : (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogH0) = N3.frac (66607886312112806948276337254127943966111387054961212341663924374377112940586011695791529907394794256622413404200662583209951691592493028) (2892453448678489428140231157580843364283328244763396511098099328180738137622966147000963499831451504313718928710198938647275078411975532435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2892453448678489428140231157580843364283328244763396511098099328180738137622966147000963499831451504313718928710198938647275078411975532435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2892453448678489428140231157580843364283328244763396511098099328180738137622966147000963499831451504313718928710198938647275078411975532435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (66607886312112806948276337254127943966111387054961212341663924374377112940586011695791529907394794256622413404200662583209951691592493028 : Int) * (2892453448678489428140231157580843364283328244763396511098099328180738137622966147000963499831451504313718928710198938647275078411975532435 : Int) = (133215772624225613896552674508255887932222774109922424683327848748754225881172023391583059814789588513244826808401325166419903383184986056 : Int) * 1 * 2892453448678489428140231157580843364283328244763396511098099328180738137622966147000963499831451504313718928710198938647275078411975532435 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogH0)) = N3.frac (133215772624225613896552674508255887932222774109922424683327848748754225881172023391583059814789588513244826808401325166419903383184986056) (2892453448678489428140231157580843364283328244763396511098099328180738137622966147000963499831451504313718928710198938647275078411975532435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16910311849643498893520321884418905086107168513486386983219003156626092195924419070407078638251909737082639996658570232013397597119181965320485071761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38062524079132357709334774804786020453476012341832965163682496707068543621922934598200922652997645417574352786892154792875262149986322399756270769045261484948091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51823707979 : Int) * (375268232424683414245870384558084796469731822220697144762345568975337183443397582582288145615363313710643898094219789482429770641 : Int) * (38062524079132357709334774804786020453476012341832965163682496707068543621922934598200922652997645417574352786892154792875262149986322399756270769045261484948091 : Int) = (19447791290972292371402675316022617455767032067208952119962886121662476447830989995339037596004017625730176278893080997980295985075131644539 : Int) * 2250846963531 * 16910311849643498893520321884418905086107168513486386983219003156626092195924419070407078638251909737082639996658570232013397597119181965320485071761 := rfl
  have hBridge31 : (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogP6) = N3.frac (19447791290972292371402675316022617455767032067208952119962886121662476447830989995339037596004017625730176278893080997980295985075131644539) (38062524079132357709334774804786020453476012341832965163682496707068543621922934598200922652997645417574352786892154792875262149986322399756270769045261484948091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2250846963531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (51823707979 : Int) * (51823707979 : Int) * (5066312053236722843987961 : Int) = (2685696708692668264441 : Int) * 2250846963531 * 2250846963531 := rfl
  have hBridge36 : (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) = N3.frac (2685696708692668264441) (5066312053236722843987961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G031082F00LogY ^ 2) = (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogY) := pow_two q11EdgeS002G031082F00LogY
  have hBridge38 : (q11EdgeS002G031082F00LogY ^ 2) = N3.frac (2685696708692668264441) (5066312053236722843987961) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5066312053236722843987961 - (2685696708692668264441 : Int) * 1) * (5066312053236722843987961 : Int) = (5063626356528030175723520 : Int) * 1 * 5066312053236722843987961 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G031082F00LogY ^ 2)) = N3.frac (5063626356528030175723520) (5066312053236722843987961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38062524079132357709334774804786020453476012341832965163682496707068543621922934598200922652997645417574352786892154792875262149986322399756270769045261484948091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5066312053236722843987961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38042346799373493873704017569151024711217286485730285483807571440734053608671067504450404392450655438029989037708796064847506139709049327485946711896113671045120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5063626356528030175723520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (19447791290972292371402675316022617455767032067208952119962886121662476447830989995339037596004017625730176278893080997980295985075131644539 : Int) * 5066312053236722843987961 * (38042346799373493873704017569151024711217286485730285483807571440734053608671067504450404392450655438029989037708796064847506139709049327485946711896113671045120 : Int) = (19447791290972292371402675316022617455767032067208952119962886121662476447830989995339037596004017625730176278893080997980295985075131644539 : Int) * 38062524079132357709334774804786020453476012341832965163682496707068543621922934598200922652997645417574352786892154792875262149986322399756270769045261484948091 * (5063626356528030175723520 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogP6) / ((1 : Rat) - (q11EdgeS002G031082F00LogY ^ 2))) = N3.frac (19447791290972292371402675316022617455767032067208952119962886121662476447830989995339037596004017625730176278893080997980295985075131644539) (38042346799373493873704017569151024711217286485730285483807571440734053608671067504450404392450655438029989037708796064847506139709049327485946711896113671045120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38042346799373493873704017569151024711217286485730285483807571440734053608671067504450404392450655438029989037708796064847506139709049327485946711896113671045120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19021173399686746936852008784575512355608643242865142741903785720367026804335533752225202196225327719014994518854398032423753069854524663742973355948056835522560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (19447791290972292371402675316022617455767032067208952119962886121662476447830989995339037596004017625730176278893080997980295985075131644539 : Int) * (19021173399686746936852008784575512355608643242865142741903785720367026804335533752225202196225327719014994518854398032423753069854524663742973355948056835522560 : Int) = (19447791290972292371402675316022617455767032067208952119962886121662476447830989995339037596004017625730176278893080997980295985075131644539 : Int) * 1 * 38042346799373493873704017569151024711217286485730285483807571440734053608671067504450404392450655438029989037708796064847506139709049327485946711896113671045120 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogP6) / ((1 : Rat) - (q11EdgeS002G031082F00LogY ^ 2)))) = N3.frac (19447791290972292371402675316022617455767032067208952119962886121662476447830989995339037596004017625730176278893080997980295985075131644539) (19021173399686746936852008784575512355608643242865142741903785720367026804335533752225202196225327719014994518854398032423753069854524663742973355948056835522560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G031082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G031082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G031082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G031082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((287833833939 : Int) * 1099511627776 - (1151335335755 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G031082F00LogUp - q11EdgeS002G031082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1151335335755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1151335335755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1151335335755 : Int) = (1 : Int) * 1099511627776 * (1151335335755 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G031082F00LogUp - q11EdgeS002G031082F00LogDown) / q11EdgeS002G031082F00LogDown) = N3.frac (1) (1151335335755) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2892453448678489428140231157580843364283328244763396511098099328180738137622966147000963499831451504313718928710198938647275078411975532435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19021173399686746936852008784575512355608643242865142741903785720367026804335533752225202196225327719014994518854398032423753069854524663742973355948056835522560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (44382737932602409519321353830676195496420167566685333064442166680856395876782912088525471791192431344368320543993595408988757162993890882066937830545465949552640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((133215772624225613896552674508255887932222774109922424683327848748754225881172023391583059814789588513244826808401325166419903383184986056 : Int) * 19021173399686746936852008784575512355608643242865142741903785720367026804335533752225202196225327719014994518854398032423753069854524663742973355948056835522560 - (19447791290972292371402675316022617455767032067208952119962886121662476447830989995339037596004017625730176278893080997980295985075131644539 : Int) * 2892453448678489428140231157580843364283328244763396511098099328180738137622966147000963499831451504313718928710198938647275078411975532435) * (44382737932602409519321353830676195496420167566685333064442166680856395876782912088525471791192431344368320543993595408988757162993890882066937830545465949552640 : Int) = (2044105749591739546756980354068497107222883961099834832999857159658168555969600453189429798795668047451416032141746780499349737847250068907647432629746634984673 : Int) * 2892453448678489428140231157580843364283328244763396511098099328180738137622966147000963499831451504313718928710198938647275078411975532435 * 19021173399686746936852008784575512355608643242865142741903785720367026804335533752225202196225327719014994518854398032423753069854524663742973355948056835522560 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogP6) / ((1 : Rat) - (q11EdgeS002G031082F00LogY ^ 2))))) = N3.frac (2044105749591739546756980354068497107222883961099834832999857159658168555969600453189429798795668047451416032141746780499349737847250068907647432629746634984673) (44382737932602409519321353830676195496420167566685333064442166680856395876782912088525471791192431344368320543993595408988757162993890882066937830545465949552640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G031082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (44382737932602409519321353830676195496420167566685333064442166680856395876782912088525471791192431344368320543993595408988757162993890882066937830545465949552640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4232667725811234428341040976588840055124298817318471247142998378835334384611407479145571879500620970188934378051147023104549137400998199660009177259966464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2044105749591739546756980354068497107222883961099834832999857159658168555969600453189429798795668047451416032141746780499349737847250068907647432629746634984673 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 44382737932602409519321353830676195496420167566685333064442166680856395876782912088525471791192431344368320543993595408988757162993890882066937830545465949552640) * (4232667725811234428341040976588840055124298817318471247142998378835334384611407479145571879500620970188934378051147023104549137400998199660009177259966464000000000000000000000 : Int) = (8996526216519797132364203776323616928421007464767852253707524861809653318851354298738804372534039584230842627037999358192563572121320573179773999613055140422003552216689315089 : Int) * 44382737932602409519321353830676195496420167566685333064442166680856395876782912088525471791192431344368320543993595408988757162993890882066937830545465949552640 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogP6) / ((1 : Rat) - (q11EdgeS002G031082F00LogY ^ 2))))) + ((q11EdgeS002G031082F00LogK : Rat) * L2.lo)) = N3.frac (8996526216519797132364203776323616928421007464767852253707524861809653318851354298738804372534039584230842627037999358192563572121320573179773999613055140422003552216689315089) (4232667725811234428341040976588840055124298817318471247142998378835334384611407479145571879500620970188934378051147023104549137400998199660009177259966464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2892453448678489428140231157580843364283328244763396511098099328180738137622966147000963499831451504313718928710198938647275078411975532435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19021173399686746936852008784575512355608643242865142741903785720367026804335533752225202196225327719014994518854398032423753069854524663742973355948056835522560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (26629642759561445711592812298405717297852100540011199838665300008513837526069747253115283074715458806620992326396157245393254297796334529240162698327279569731584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((133215772624225613896552674508255887932222774109922424683327848748754225881172023391583059814789588513244826808401325166419903383184986056 : Int) * 19021173399686746936852008784575512355608643242865142741903785720367026804335533752225202196225327719014994518854398032423753069854524663742973355948056835522560 + (19447791290972292371402675316022617455767032067208952119962886121662476447830989995339037596004017625730176278893080997980295985075131644539 : Int) * 2892453448678489428140231157580843364283328244763396511098099328180738137622966147000963499831451504313718928710198938647275078411975532435) * (26629642759561445711592812298405717297852100540011199838665300008513837526069747253115283074715458806620992326396157245393254297796334529240162698327279569731584 : Int) = (1226463449755043728108642028055820682973657867544764228676061985583086199517656353054312813331327600457798924553859317651654336289250668138933288336058349595513 : Int) * 2892453448678489428140231157580843364283328244763396511098099328180738137622966147000963499831451504313718928710198938647275078411975532435 * 19021173399686746936852008784575512355608643242865142741903785720367026804335533752225202196225327719014994518854398032423753069854524663742973355948056835522560 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogP6) / ((1 : Rat) - (q11EdgeS002G031082F00LogY ^ 2))))) = N3.frac (1226463449755043728108642028055820682973657867544764228676061985583086199517656353054312813331327600457798924553859317651654336289250668138933288336058349595513) (26629642759561445711592812298405717297852100540011199838665300008513837526069747253115283074715458806620992326396157245393254297796334529240162698327279569731584) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (26629642759561445711592812298405717297852100540011199838665300008513837526069747253115283074715458806620992326396157245393254297796334529240162698327279569731584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1151335335755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (133148213797807228557964061492028586489260502700055999193326500042569187630348736265576415373577294033104961631980786226966271488981672646200813491636397848657920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1226463449755043728108642028055820682973657867544764228676061985583086199517656353054312813331327600457798924553859317651654336289250668138933288336058349595513 : Int) * 1151335335755 + (1 : Int) * 26629642759561445711592812298405717297852100540011199838665300008513837526069747253115283074715458806620992326396157245393254297796334529240162698327279569731584) * (133148213797807228557964061492028586489260502700055999193326500042569187630348736265576415373577294033104961631980786226966271488981672646200813491636397848657920 : Int) = (6132317248890865411438584350723149703612457550443022975309717893220885195462744871396183347225742448774087028047434078624609635453702539857269687309364152883549 : Int) * 26629642759561445711592812298405717297852100540011199838665300008513837526069747253115283074715458806620992326396157245393254297796334529240162698327279569731584 * 1151335335755 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogP6) / ((1 : Rat) - (q11EdgeS002G031082F00LogY ^ 2))))) + ((q11EdgeS002G031082F00LogUp - q11EdgeS002G031082F00LogDown) / q11EdgeS002G031082F00LogDown)) = N3.frac (6132317248890865411438584350723149703612457550443022975309717893220885195462744871396183347225742448774087028047434078624609635453702539857269687309364152883549) (133148213797807228557964061492028586489260502700055999193326500042569187630348736265576415373577294033104961631980786226966271488981672646200813491636397848657920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G031082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (133148213797807228557964061492028586489260502700055999193326500042569187630348736265576415373577294033104961631980786226966271488981672646200813491636397848657920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12698003177433703285023122929766520165372896451955413741428995136506003153834222437436715638501862910566803134153441069313647412202994598980027531779899392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6132317248890865411438584350723149703612457550443022975309717893220885195462744871396183347225742448774087028047434078624609635453702539857269687309364152883549 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 133148213797807228557964061492028586489260502700055999193326500042569187630348736265576415373577294033104961631980786226966271488981672646200813491636397848657920) * (12698003177433703285023122929766520165372896451955413741428995136506003153834222437436715638501862910566803134153441069313647412202994598980027531779899392000000000000000000000 : Int) = (26989578649570420332674494562032744254846314196864325292519242821431552760998750073107320549560296749825455601922306258173908377917143815240084385531886718136064180712692799693 : Int) * 133148213797807228557964061492028586489260502700055999193326500042569187630348736265576415373577294033104961631980786226966271488981672646200813491636397848657920 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogP6) / ((1 : Rat) - (q11EdgeS002G031082F00LogY ^ 2))))) + ((q11EdgeS002G031082F00LogUp - q11EdgeS002G031082F00LogDown) / q11EdgeS002G031082F00LogDown)) + ((q11EdgeS002G031082F00LogK : Rat) * L2.hi)) = N3.frac (26989578649570420332674494562032744254846314196864325292519242821431552760998750073107320549560296749825455601922306258173908377917143815240084385531886718136064180712692799693) (12698003177433703285023122929766520165372896451955413741428995136506003153834222437436715638501862910566803134153441069313647412202994598980027531779899392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4232667725811234428341040976588840055124298817318471247142998378835334384611407479145571879500620970188934378051147023104549137400998199660009177259966464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2337009617914 : Int) * 4232667725811234428341040976588840055124298817318471247142998378835334384611407479145571879500620970188934378051147023104549137400998199660009177259966464000000000000000000000 ≤ (8996526216519797132364203776323616928421007464767852253707524861809653318851354298738804372534039584230842627037999358192563572121320573179773999613055140422003552216689315089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108479669084239796843741617554918182145626089177086386035143177361597384642918204159106559494522558508411317747944768729267181970706540304528104747745169026281907172948312064 rfl
  have hInt114 : (8996526216519797132364203776323616928421007464767852253707524861809653318851354298738804372534039584230842627037999358192563572121320573179773999613055140422003552216689315089 : Int) * 1099511627776 < ((2337009617914 : Int)+1) * 4232667725811234428341040976588840055124298817318471247142998378835334384611407479145571879500620970188934378051147023104549137400998199660009177259966464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4124188056726994631497299359033921872978672728141384861107855201473736999968489274986465320006098411680523060303202254375281955430291659355481072512221294973718092827051687935 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogP6) / ((1 : Rat) - (q11EdgeS002G031082F00LogY ^ 2))))) + ((q11EdgeS002G031082F00LogK : Rat) * L2.lo))) = N3.frac (2337009617914) 1099511627776 := root129_rdn_cert (2337009617914 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (12698003177433703285023122929766520165372896451955413741428995136506003153834222437436715638501862910566803134153441069313647412202994598980027531779899392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2337009617915 : Int)-1) * 12698003177433703285023122929766520165372896451955413741428995136506003153834222437436715638501862910566803134153441069313647412202994598980027531779899392000000000000000000000 < (26989578649570420332674494562032744254846314196864325292519242821431552760998750073107320549560296749825455601922306258173908377917143815240084385531886718136064180712692799693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12451881921525798709975294150894268792424691381038914068350771303567637772364435898549572461256387030021831363782976877327299982396382817622338566937519697420683974685143072767 rfl
  have hInt118 : (26989578649570420332674494562032744254846314196864325292519242821431552760998750073107320549560296749825455601922306258173908377917143815240084385531886718136064180712692799693 : Int) * 1099511627776 ≤ (2337009617915 : Int) * 12698003177433703285023122929766520165372896451955413741428995136506003153834222437436715638501862910566803134153441069313647412202994598980027531779899392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 246121255907904575047828778872251372948205070916499673078223832938365381469786538887143177245475880544971770370464191986347429806611781357688964842379694579316025314856927232 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogP6) / ((1 : Rat) - (q11EdgeS002G031082F00LogY ^ 2))))) + ((q11EdgeS002G031082F00LogUp - q11EdgeS002G031082F00LogDown) / q11EdgeS002G031082F00LogDown)) + ((q11EdgeS002G031082F00LogK : Rat) * L2.hi))) = N3.frac (2337009617915) 1099511627776 := root129_rup_cert (2337009617915 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G031082F00LogPositive.lo = N3.frac (1168504808957) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G031082F00LogPositive.hi = N3.frac (2337009617915) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2337009617914 : Int) * 549755813888 = (1168504808957 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogP6) / ((1 : Rat) - (q11EdgeS002G031082F00LogY ^ 2))))) + ((q11EdgeS002G031082F00LogK : Rat) * L2.lo))) = q11EdgeS002G031082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2337009617915 : Int) * 1099511627776 = (2337009617915 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082F00LogY * q11EdgeS002G031082F00LogP6) / ((1 : Rat) - (q11EdgeS002G031082F00LogY ^ 2))))) + ((q11EdgeS002G031082F00LogUp - q11EdgeS002G031082F00LogDown) / q11EdgeS002G031082F00LogDown)) + ((q11EdgeS002G031082F00LogK : Rat) * L2.hi))) = q11EdgeS002G031082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G031082F00LogValue : QI := ⟨((1168504808957 : Rat) / 549755813888), ((2337009617915 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G031082F00LogValue_exact : logI q11EdgeS002G031082F00LogArgument = q11EdgeS002G031082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G031082F00LogArgument q11EdgeS002G031082F00LogK q11EdgeS002G031082F00LogPositive q11EdgeS002G031082F00LogValue q11EdgeS002G031082F00LogK_exact q11EdgeS002G031082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F00LogArgument = N3.frac (544041732816362580414382252723502989161) (64944177496557835733102512254025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64944177496557835733102512254025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64944177496557835733102512254024999999 rfl
  have hInt7 : (0 : Int) * 64944177496557835733102512254025000000 < (544041732816362580414382252723502989161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544041732816362580414382252723502989160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G031082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082F00LogPositive.lo = N3.frac (1168504808957) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G031082F00LogPositive.hi = N3.frac (2337009617915) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G031082F00LogValue.lo = N3.frac (1168504808957) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G031082F00LogValue.hi = N3.frac (2337009617915) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1168504808957 : Int) * 549755813888 = (1168504808957 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G031082F00LogPositive.lo = q11EdgeS002G031082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2337009617915 : Int) * 1099511627776 = (2337009617915 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G031082F00LogPositive.hi = q11EdgeS002G031082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G031082F00AtanMagnitude : Rat := ((7757255501662764623 : Rat) / 523515526000000000)
def q11EdgeS002G031082F00AtanReduced : Rat := ((523515526000000000 : Rat) / 7757255501662764623)
def q11EdgeS002G031082F00AtanRatio : Rat := ((523515526000000000 : Rat) / 7757255501662764623)
def q11EdgeS002G031082F00AtanDown : Rat := ((74202971403 : Rat) / 1099511627776)
def q11EdgeS002G031082F00AtanUp : Rat := ((18550742851 : Rat) / 274877906944)
def q11EdgeS002G031082F00AtanIndex : Nat := 0
theorem q11EdgeS002G031082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G031082F00AtanArgument = q11EdgeS002G031082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G031082F00AtanArgument = N3.frac (7757255501662764623) (523515526000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (523515526000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523515525999999999 rfl
  have hInt5 : (0 : Int) * 523515526000000000 ≤ (7757255501662764623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7757255501662764623 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G031082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G031082F00AtanMagnitude = N3.frac (7757255501662764623) (523515526000000000) := rfl
  have hInt8 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7757255501662764623 : Int) * 523515526000000000 = (7757255501662764623 : Int) * 523515526000000000 := rfl
  have hBridge11 : q11EdgeS002G031082F00AtanArgument = q11EdgeS002G031082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G031082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G031082F00AtanMagnitude = q11EdgeS002G031082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G031082F00AtanMagnitude = N3.frac (7757255501662764623) (523515526000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (523515526000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523515525999999999 rfl
  have hInt5 : (1 : Int) * 523515526000000000 < (7757255501662764623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7233739975662764622 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G031082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (523515526000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7757255501662764623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7757255501662764623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 523515526000000000 * (7757255501662764623 : Int) = (523515526000000000 : Int) * 1 * (7757255501662764623 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G031082F00AtanMagnitude) = N3.frac (523515526000000000) (7757255501662764623) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G031082F00AtanReduced = N3.frac (523515526000000000) (7757255501662764623) := rfl
  have hInt14 : (7757255501662764623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7757255501662764623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (523515526000000000 : Int) * 7757255501662764623 = (523515526000000000 : Int) * 7757255501662764623 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G031082F00AtanMagnitude) = q11EdgeS002G031082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G031082F00AtanIndex_exact : atIdx q11EdgeS002G031082F00AtanReduced = q11EdgeS002G031082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G031082F00AtanReduced = N3.frac (523515526000000000) (7757255501662764623) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7757255501662764623 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757255501662764622 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (523515526000000000 : Int) * 8 < (1 : Int) * 7757255501662764623 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3569131293662764622 rfl
  have hBridge13 : q11EdgeS002G031082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G031082F00AtanIndex]
theorem q11EdgeS002G031082F00AtanRatio_exact : (q11EdgeS002G031082F00AtanReduced - (q11EdgeS002G031082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G031082F00AtanReduced * ((q11EdgeS002G031082F00AtanIndex : Rat) / 4)) = q11EdgeS002G031082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G031082F00AtanReduced = N3.frac (523515526000000000) (7757255501662764623) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G031082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G031082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G031082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G031082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7757255501662764623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7757255501662764623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((523515526000000000 : Int) * 1 - (0 : Int) * 7757255501662764623) * (7757255501662764623 : Int) = (523515526000000000 : Int) * 7757255501662764623 * 1 := rfl
  have hBridge16 : (q11EdgeS002G031082F00AtanReduced - ((q11EdgeS002G031082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (523515526000000000) (7757255501662764623) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7757255501662764623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (523515526000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7757255501662764623 * 1 := rfl
  have hBridge22 : (q11EdgeS002G031082F00AtanReduced * ((q11EdgeS002G031082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G031082F00AtanReduced * ((q11EdgeS002G031082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7757255501662764623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7757255501662764623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (523515526000000000 : Int) * 1 * (7757255501662764623 : Int) = (523515526000000000 : Int) * 7757255501662764623 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082F00AtanReduced - ((q11EdgeS002G031082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082F00AtanReduced * ((q11EdgeS002G031082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (523515526000000000) (7757255501662764623) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G031082F00AtanRatio = N3.frac (523515526000000000) (7757255501662764623) := rfl
  have hInt35 : (7757255501662764623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7757255501662764623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (523515526000000000 : Int) * 7757255501662764623 = (523515526000000000 : Int) * 7757255501662764623 := rfl
  have hBridge38 : ((q11EdgeS002G031082F00AtanReduced - ((q11EdgeS002G031082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082F00AtanReduced * ((q11EdgeS002G031082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G031082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G031082F00AtanDown_exact : rdn q11EdgeS002G031082F00AtanRatio = q11EdgeS002G031082F00AtanDown := by
  have hBridge1 : q11EdgeS002G031082F00AtanRatio = N3.frac (523515526000000000) (7757255501662764623) := rfl
  have hInt2 : 0 < (7757255501662764623 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (74202971403 : Int) * 7757255501662764623 ≤ (523515526000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2622307905610923931 rfl
  have hInt4 : (523515526000000000 : Int) * 1099511627776 < ((74202971403 : Int)+1) * 7757255501662764623 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5134947596051840691 rfl
  have hBridge5 : (rdn q11EdgeS002G031082F00AtanRatio) = N3.frac (74202971403) 1099511627776 := root129_rdn_cert (74202971403 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082F00AtanDown = N3.frac (74202971403) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74202971403 : Int) * 1099511627776 = (74202971403 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G031082F00AtanRatio) = q11EdgeS002G031082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G031082F00AtanUp_exact : rup q11EdgeS002G031082F00AtanRatio = q11EdgeS002G031082F00AtanUp := by
  have hBridge1 : q11EdgeS002G031082F00AtanRatio = N3.frac (523515526000000000) (7757255501662764623) := rfl
  have hInt2 : 0 < (7757255501662764623 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((74202971404 : Int)-1) * 7757255501662764623 < (523515526000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2622307905610923930 rfl
  have hInt4 : (523515526000000000 : Int) * 1099511627776 ≤ (74202971404 : Int) * 7757255501662764623 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5134947596051840692 rfl
  have hBridge5 : (rup q11EdgeS002G031082F00AtanRatio) = N3.frac (74202971404) 1099511627776 := root129_rup_cert (74202971404 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082F00AtanUp = N3.frac (18550742851) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74202971404 : Int) * 274877906944 = (18550742851 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G031082F00AtanRatio) = q11EdgeS002G031082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G031082F00AtanH0 : Rat := ((90241908770277581885348077916725925693412348501259058427349496650877926771897481596762254217516654102641092949729221668127 : Rat) / (35 * 2 ^ 400))
def q11EdgeS002G031082F00AtanH1 : Rat := ((74555912072406088604349813694351846146647695094143804178116185902929972071325914600786656469596411 : Rat) / (105 * 2 ^ 320))
def q11EdgeS002G031082F00AtanH2 : Rat := ((12327835721929594694252265608800315697624486506859504314511891828838667087 : Rat) / (35 * 2 ^ 240))
def q11EdgeS002G031082F00AtanH3 : Rat := ((1456343696131786217348622678319613663371178045541 : Rat) / (7 * 2 ^ 160))
def q11EdgeS002G031082F00AtanH4 : Rat := ((1204420844279600999970205 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G031082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082F00AtanP1 : Rat := ((5506080965034435788409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G031082F00AtanP2 : Rat := ((30316927593514543703148310892893349418751281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G031082F00AtanP3 : Rat := ((166927457940977673838386765566888023550733667625853587249513701929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G031082F00AtanP4 : Rat := ((919116098710403542032827610182651282280133602014938452086590527206488555612773339140961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G031082F00AtanP5 : Rat := ((5060727655766064477754026523693582987911708337110569468463778070194173076490941591256496305951699530820921049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G031082F00AtanP6 : Rat := ((27864776214636870260673646179372947527306168424519119243689037036934084490288203384150971379635155467290947064084026096313858321041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G031082F00AtanH6_exact : hsum (-q11EdgeS002G031082F00AtanDown ^ 2) 6 0 = q11EdgeS002G031082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G031082F00AtanDown = N3.frac (74202971403) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74202971403 : Int) * (74202971403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5506080965034435788409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F00AtanDown ^ 2) = (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) := pow_two q11EdgeS002G031082F00AtanDown
  have hBridge8 : (q11EdgeS002G031082F00AtanDown ^ 2) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F00AtanDown ^ 2)) = N3.frac (-5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G031082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G031082F00AtanH5_exact : hsum (-q11EdgeS002G031082F00AtanDown ^ 2) 5 1 = q11EdgeS002G031082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G031082F00AtanDown = N3.frac (74202971403) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74202971403 : Int) * (74202971403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5506080965034435788409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F00AtanDown ^ 2) = (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) := pow_two q11EdgeS002G031082F00AtanDown
  have hBridge8 : (q11EdgeS002G031082F00AtanDown ^ 2) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F00AtanDown ^ 2)) = N3.frac (-5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5506080965034435788409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F00AtanDown ^ 2)) * q11EdgeS002G031082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082F00AtanDown ^ 2)) * q11EdgeS002G031082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082F00AtanDown ^ 2)) * q11EdgeS002G031082F00AtanH6)) = q11EdgeS002G031082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F00AtanDown ^ 2) 5 0 q11EdgeS002G031082F00AtanH6 q11EdgeS002G031082F00AtanH5 q11EdgeS002G031082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a90ab8dbce3539c9 : q11EdgeS002G031082F00AtanH4 = N3.frac (1204420844279600999970205) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G031082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F00AtanH4_exact : hsum (-q11EdgeS002G031082F00AtanDown ^ 2) 4 2 = q11EdgeS002G031082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G031082F00AtanDown = N3.frac (74202971403) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74202971403 : Int) * (74202971403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5506080965034435788409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F00AtanDown ^ 2) = (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) := pow_two q11EdgeS002G031082F00AtanDown
  have hBridge8 : (q11EdgeS002G031082F00AtanDown ^ 2) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F00AtanDown ^ 2)) = N3.frac (-5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F00AtanH4 = N3.frac (1204420844279600999970205) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a90ab8dbce3539c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-5506080965034435788409 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-500552815003130526219 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F00AtanDown ^ 2)) * q11EdgeS002G031082F00AtanH5) = N3.frac (-500552815003130526219) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-500552815003130526219 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1204420844279600999970205 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082F00AtanDown ^ 2)) * q11EdgeS002G031082F00AtanH5)) = N3.frac (1204420844279600999970205) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1204420844279600999970205 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1204420844279600999970205 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082F00AtanDown ^ 2)) * q11EdgeS002G031082F00AtanH5)) = q11EdgeS002G031082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F00AtanDown ^ 2) 4 1 q11EdgeS002G031082F00AtanH5 q11EdgeS002G031082F00AtanH4 q11EdgeS002G031082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2dd1fcecbce144f4 : q11EdgeS002G031082F00AtanH3 = N3.frac (1456343696131786217348622678319613663371178045541) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G031082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F00AtanH3_exact : hsum (-q11EdgeS002G031082F00AtanDown ^ 2) 3 3 = q11EdgeS002G031082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G031082F00AtanDown = N3.frac (74202971403) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74202971403 : Int) * (74202971403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5506080965034435788409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F00AtanDown ^ 2) = (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) := pow_two q11EdgeS002G031082F00AtanDown
  have hBridge8 : (q11EdgeS002G031082F00AtanDown ^ 2) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F00AtanDown ^ 2)) = N3.frac (-5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F00AtanH3 = N3.frac (1456343696131786217348622678319613663371178045541) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2dd1fcecbce144f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F00AtanH4 = N3.frac (1204420844279600999970205) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a90ab8dbce3539c9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-5506080965034435788409 : Int) * (1204420844279600999970205 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-736848742730957265008879199524193754964928205 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F00AtanDown ^ 2)) * q11EdgeS002G031082F00AtanH4) = N3.frac (-736848742730957265008879199524193754964928205) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-736848742730957265008879199524193754964928205 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1456343696131786217348622678319613663371178045541 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082F00AtanDown ^ 2)) * q11EdgeS002G031082F00AtanH4)) = N3.frac (1456343696131786217348622678319613663371178045541) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1456343696131786217348622678319613663371178045541 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1456343696131786217348622678319613663371178045541 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082F00AtanDown ^ 2)) * q11EdgeS002G031082F00AtanH4)) = q11EdgeS002G031082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F00AtanDown ^ 2) 3 2 q11EdgeS002G031082F00AtanH4 q11EdgeS002G031082F00AtanH3 q11EdgeS002G031082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fa3975055df57a75 : q11EdgeS002G031082F00AtanH2 = N3.frac (12327835721929594694252265608800315697624486506859504314511891828838667087) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G031082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F00AtanH2_exact : hsum (-q11EdgeS002G031082F00AtanDown ^ 2) 2 4 = q11EdgeS002G031082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G031082F00AtanDown = N3.frac (74202971403) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74202971403 : Int) * (74202971403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5506080965034435788409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F00AtanDown ^ 2) = (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) := pow_two q11EdgeS002G031082F00AtanDown
  have hBridge8 : (q11EdgeS002G031082F00AtanDown ^ 2) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F00AtanDown ^ 2)) = N3.frac (-5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F00AtanH2 = N3.frac (12327835721929594694252265608800315697624486506859504314511891828838667087) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fa3975055df57a75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F00AtanH3 = N3.frac (1456343696131786217348622678319613663371178045541) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2dd1fcecbce144f4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-5506080965034435788409 : Int) * (1456343696131786217348622678319613663371178045541 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-8018746303819122566163379280022782633580154253965678467870316041934269 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F00AtanDown ^ 2)) * q11EdgeS002G031082F00AtanH3) = N3.frac (-8018746303819122566163379280022782633580154253965678467870316041934269) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-8018746303819122566163379280022782633580154253965678467870316041934269 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12327835721929594694252265608800315697624486506859504314511891828838667087 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082F00AtanDown ^ 2)) * q11EdgeS002G031082F00AtanH3)) = N3.frac (12327835721929594694252265608800315697624486506859504314511891828838667087) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12327835721929594694252265608800315697624486506859504314511891828838667087 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12327835721929594694252265608800315697624486506859504314511891828838667087 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082F00AtanDown ^ 2)) * q11EdgeS002G031082F00AtanH3)) = q11EdgeS002G031082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F00AtanDown ^ 2) 2 3 q11EdgeS002G031082F00AtanH3 q11EdgeS002G031082F00AtanH2 q11EdgeS002G031082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b086e52ea56133d1 : q11EdgeS002G031082F00AtanH1 = N3.frac (74555912072406088604349813694351846146647695094143804178116185902929972071325914600786656469596411) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G031082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F00AtanH1_exact : hsum (-q11EdgeS002G031082F00AtanDown ^ 2) 1 5 = q11EdgeS002G031082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G031082F00AtanDown = N3.frac (74202971403) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74202971403 : Int) * (74202971403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5506080965034435788409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F00AtanDown ^ 2) = (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) := pow_two q11EdgeS002G031082F00AtanDown
  have hBridge8 : (q11EdgeS002G031082F00AtanDown ^ 2) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F00AtanDown ^ 2)) = N3.frac (-5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F00AtanH1 = N3.frac (74555912072406088604349813694351846146647695094143804178116185902929972071325914600786656469596411) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b086e52ea56133d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F00AtanH2 = N3.frac (12327835721929594694252265608800315697624486506859504314511891828838667087) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fa3975055df57a75
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-5506080965034435788409 : Int) * (12327835721929594694252265608800315697624486506859504314511891828838667087 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-67878061608588093158648673860825954815654396113014256676756790282572776998834883339005524394583 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F00AtanDown ^ 2)) * q11EdgeS002G031082F00AtanH2) = N3.frac (-67878061608588093158648673860825954815654396113014256676756790282572776998834883339005524394583) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-67878061608588093158648673860825954815654396113014256676756790282572776998834883339005524394583 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74555912072406088604349813694351846146647695094143804178116185902929972071325914600786656469596411 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082F00AtanDown ^ 2)) * q11EdgeS002G031082F00AtanH2)) = N3.frac (74555912072406088604349813694351846146647695094143804178116185902929972071325914600786656469596411) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74555912072406088604349813694351846146647695094143804178116185902929972071325914600786656469596411 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74555912072406088604349813694351846146647695094143804178116185902929972071325914600786656469596411 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082F00AtanDown ^ 2)) * q11EdgeS002G031082F00AtanH2)) = q11EdgeS002G031082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F00AtanDown ^ 2) 1 4 q11EdgeS002G031082F00AtanH2 q11EdgeS002G031082F00AtanH1 q11EdgeS002G031082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_41628e74e51e761f : q11EdgeS002G031082F00AtanH0 = N3.frac (90241908770277581885348077916725925693412348501259058427349496650877926771897481596762254217516654102641092949729221668127) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G031082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F00AtanH0_exact : hsum (-q11EdgeS002G031082F00AtanDown ^ 2) 0 6 = q11EdgeS002G031082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G031082F00AtanDown = N3.frac (74202971403) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74202971403 : Int) * (74202971403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5506080965034435788409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F00AtanDown ^ 2) = (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) := pow_two q11EdgeS002G031082F00AtanDown
  have hBridge8 : (q11EdgeS002G031082F00AtanDown ^ 2) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F00AtanDown ^ 2)) = N3.frac (-5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F00AtanH0 = N3.frac (90241908770277581885348077916725925693412348501259058427349496650877926771897481596762254217516654102641092949729221668127) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_41628e74e51e761f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F00AtanH1 = N3.frac (74555912072406088604349813694351846146647695094143804178116185902929972071325914600786656469596411) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b086e52ea56133d1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-5506080965034435788409 : Int) * (74555912072406088604349813694351846146647695094143804178116185902929972071325914600786656469596411 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-136836962764218752609093103379489908127354247763764521723580828044739998691960215275333147288169997615518069316940600033 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F00AtanDown ^ 2)) * q11EdgeS002G031082F00AtanH1) = N3.frac (-136836962764218752609093103379489908127354247763764521723580828044739998691960215275333147288169997615518069316940600033) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-136836962764218752609093103379489908127354247763764521723580828044739998691960215275333147288169997615518069316940600033 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90241908770277581885348077916725925693412348501259058427349496650877926771897481596762254217516654102641092949729221668127 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082F00AtanDown ^ 2)) * q11EdgeS002G031082F00AtanH1)) = N3.frac (90241908770277581885348077916725925693412348501259058427349496650877926771897481596762254217516654102641092949729221668127) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90241908770277581885348077916725925693412348501259058427349496650877926771897481596762254217516654102641092949729221668127 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90241908770277581885348077916725925693412348501259058427349496650877926771897481596762254217516654102641092949729221668127 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082F00AtanDown ^ 2)) * q11EdgeS002G031082F00AtanH1)) = q11EdgeS002G031082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F00AtanDown ^ 2) 0 5 q11EdgeS002G031082F00AtanH1 q11EdgeS002G031082F00AtanH0 q11EdgeS002G031082F00AtanH1_exact hBridge33
theorem q11EdgeS002G031082F00AtanP0_exact : (q11EdgeS002G031082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G031082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G031082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e81ab015be4e9ee3 : q11EdgeS002G031082F00AtanP1 = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G031082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F00AtanP1_exact : (q11EdgeS002G031082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G031082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G031082F00AtanP1 = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e81ab015be4e9ee3
  have hBridge2 : q11EdgeS002G031082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082F00AtanDown = N3.frac (74202971403) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74202971403 : Int) * (74202971403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5506080965034435788409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F00AtanDown ^ 2) = (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) := pow_two q11EdgeS002G031082F00AtanDown
  have hBridge10 : (q11EdgeS002G031082F00AtanDown ^ 2) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5506080965034435788409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5506080965034435788409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F00AtanP0 * (q11EdgeS002G031082F00AtanDown ^ 2)) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5506080965034435788409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5506080965034435788409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F00AtanP0 * (q11EdgeS002G031082F00AtanDown ^ 2)) = q11EdgeS002G031082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F00AtanDown ^ 2) 0 q11EdgeS002G031082F00AtanP0 q11EdgeS002G031082F00AtanP1 q11EdgeS002G031082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_371eeb5e8019d37b : q11EdgeS002G031082F00AtanP2 = N3.frac (30316927593514543703148310892893349418751281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G031082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F00AtanP2_exact : (q11EdgeS002G031082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G031082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G031082F00AtanP2 = N3.frac (30316927593514543703148310892893349418751281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_371eeb5e8019d37b
  have hBridge2 : q11EdgeS002G031082F00AtanP1 = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e81ab015be4e9ee3
  have hBridge3 : q11EdgeS002G031082F00AtanDown = N3.frac (74202971403) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74202971403 : Int) * (74202971403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5506080965034435788409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F00AtanDown ^ 2) = (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) := pow_two q11EdgeS002G031082F00AtanDown
  have hBridge10 : (q11EdgeS002G031082F00AtanDown ^ 2) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5506080965034435788409 : Int) * (5506080965034435788409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (30316927593514543703148310892893349418751281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F00AtanP1 * (q11EdgeS002G031082F00AtanDown ^ 2)) = N3.frac (30316927593514543703148310892893349418751281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30316927593514543703148310892893349418751281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (30316927593514543703148310892893349418751281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F00AtanP1 * (q11EdgeS002G031082F00AtanDown ^ 2)) = q11EdgeS002G031082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F00AtanDown ^ 2) 1 q11EdgeS002G031082F00AtanP1 q11EdgeS002G031082F00AtanP2 q11EdgeS002G031082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cee5c7dd823c0cbd : q11EdgeS002G031082F00AtanP3 = N3.frac (166927457940977673838386765566888023550733667625853587249513701929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G031082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F00AtanP3_exact : (q11EdgeS002G031082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G031082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G031082F00AtanP3 = N3.frac (166927457940977673838386765566888023550733667625853587249513701929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cee5c7dd823c0cbd
  have hBridge2 : q11EdgeS002G031082F00AtanP2 = N3.frac (30316927593514543703148310892893349418751281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_371eeb5e8019d37b
  have hBridge3 : q11EdgeS002G031082F00AtanDown = N3.frac (74202971403) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74202971403 : Int) * (74202971403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5506080965034435788409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F00AtanDown ^ 2) = (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) := pow_two q11EdgeS002G031082F00AtanDown
  have hBridge10 : (q11EdgeS002G031082F00AtanDown ^ 2) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30316927593514543703148310892893349418751281 : Int) * (5506080965034435788409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (166927457940977673838386765566888023550733667625853587249513701929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F00AtanP2 * (q11EdgeS002G031082F00AtanDown ^ 2)) = N3.frac (166927457940977673838386765566888023550733667625853587249513701929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166927457940977673838386765566888023550733667625853587249513701929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (166927457940977673838386765566888023550733667625853587249513701929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F00AtanP2 * (q11EdgeS002G031082F00AtanDown ^ 2)) = q11EdgeS002G031082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F00AtanDown ^ 2) 2 q11EdgeS002G031082F00AtanP2 q11EdgeS002G031082F00AtanP3 q11EdgeS002G031082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_070971c242d959a5 : q11EdgeS002G031082F00AtanP4 = N3.frac (919116098710403542032827610182651282280133602014938452086590527206488555612773339140961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G031082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F00AtanP4_exact : (q11EdgeS002G031082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G031082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G031082F00AtanP4 = N3.frac (919116098710403542032827610182651282280133602014938452086590527206488555612773339140961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_070971c242d959a5
  have hBridge2 : q11EdgeS002G031082F00AtanP3 = N3.frac (166927457940977673838386765566888023550733667625853587249513701929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cee5c7dd823c0cbd
  have hBridge3 : q11EdgeS002G031082F00AtanDown = N3.frac (74202971403) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74202971403 : Int) * (74202971403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5506080965034435788409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F00AtanDown ^ 2) = (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) := pow_two q11EdgeS002G031082F00AtanDown
  have hBridge10 : (q11EdgeS002G031082F00AtanDown ^ 2) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (166927457940977673838386765566888023550733667625853587249513701929 : Int) * (5506080965034435788409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (919116098710403542032827610182651282280133602014938452086590527206488555612773339140961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F00AtanP3 * (q11EdgeS002G031082F00AtanDown ^ 2)) = N3.frac (919116098710403542032827610182651282280133602014938452086590527206488555612773339140961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (919116098710403542032827610182651282280133602014938452086590527206488555612773339140961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (919116098710403542032827610182651282280133602014938452086590527206488555612773339140961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F00AtanP3 * (q11EdgeS002G031082F00AtanDown ^ 2)) = q11EdgeS002G031082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F00AtanDown ^ 2) 3 q11EdgeS002G031082F00AtanP3 q11EdgeS002G031082F00AtanP4 q11EdgeS002G031082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a358c6160ecca3c6 : q11EdgeS002G031082F00AtanP5 = N3.frac (5060727655766064477754026523693582987911708337110569468463778070194173076490941591256496305951699530820921049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G031082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F00AtanP5_exact : (q11EdgeS002G031082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G031082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G031082F00AtanP5 = N3.frac (5060727655766064477754026523693582987911708337110569468463778070194173076490941591256496305951699530820921049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a358c6160ecca3c6
  have hBridge2 : q11EdgeS002G031082F00AtanP4 = N3.frac (919116098710403542032827610182651282280133602014938452086590527206488555612773339140961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_070971c242d959a5
  have hBridge3 : q11EdgeS002G031082F00AtanDown = N3.frac (74202971403) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74202971403 : Int) * (74202971403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5506080965034435788409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F00AtanDown ^ 2) = (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) := pow_two q11EdgeS002G031082F00AtanDown
  have hBridge10 : (q11EdgeS002G031082F00AtanDown ^ 2) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (919116098710403542032827610182651282280133602014938452086590527206488555612773339140961 : Int) * (5506080965034435788409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5060727655766064477754026523693582987911708337110569468463778070194173076490941591256496305951699530820921049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F00AtanP4 * (q11EdgeS002G031082F00AtanDown ^ 2)) = N3.frac (5060727655766064477754026523693582987911708337110569468463778070194173076490941591256496305951699530820921049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5060727655766064477754026523693582987911708337110569468463778070194173076490941591256496305951699530820921049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5060727655766064477754026523693582987911708337110569468463778070194173076490941591256496305951699530820921049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F00AtanP4 * (q11EdgeS002G031082F00AtanDown ^ 2)) = q11EdgeS002G031082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F00AtanDown ^ 2) 4 q11EdgeS002G031082F00AtanP4 q11EdgeS002G031082F00AtanP5 q11EdgeS002G031082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aafa90b894d41890 : q11EdgeS002G031082F00AtanP6 = N3.frac (27864776214636870260673646179372947527306168424519119243689037036934084490288203384150971379635155467290947064084026096313858321041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G031082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F00AtanP6_exact : (q11EdgeS002G031082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G031082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G031082F00AtanP6 = N3.frac (27864776214636870260673646179372947527306168424519119243689037036934084490288203384150971379635155467290947064084026096313858321041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aafa90b894d41890
  have hBridge2 : q11EdgeS002G031082F00AtanP5 = N3.frac (5060727655766064477754026523693582987911708337110569468463778070194173076490941591256496305951699530820921049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a358c6160ecca3c6
  have hBridge3 : q11EdgeS002G031082F00AtanDown = N3.frac (74202971403) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74202971403 : Int) * (74202971403 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5506080965034435788409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F00AtanDown ^ 2) = (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanDown) := pow_two q11EdgeS002G031082F00AtanDown
  have hBridge10 : (q11EdgeS002G031082F00AtanDown ^ 2) = N3.frac (5506080965034435788409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5060727655766064477754026523693582987911708337110569468463778070194173076490941591256496305951699530820921049 : Int) * (5506080965034435788409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (27864776214636870260673646179372947527306168424519119243689037036934084490288203384150971379635155467290947064084026096313858321041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F00AtanP5 * (q11EdgeS002G031082F00AtanDown ^ 2)) = N3.frac (27864776214636870260673646179372947527306168424519119243689037036934084490288203384150971379635155467290947064084026096313858321041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27864776214636870260673646179372947527306168424519119243689037036934084490288203384150971379635155467290947064084026096313858321041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (27864776214636870260673646179372947527306168424519119243689037036934084490288203384150971379635155467290947064084026096313858321041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F00AtanP5 * (q11EdgeS002G031082F00AtanDown ^ 2)) = q11EdgeS002G031082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F00AtanDown ^ 2) 5 q11EdgeS002G031082F00AtanP5 q11EdgeS002G031082F00AtanP6 q11EdgeS002G031082F00AtanP5_exact hBridge19
def q11EdgeS002G031082F00AtanSeries : QI := ⟨((105237997318571056086052065920398370626708877536789623040823788130170390033872008790440628182271129064794769038527582093035352014669237275066849958273397699823 : Rat) / (455 * 2 ^ 520)), ((105237997319991596411889324784276176119405375668477604032078756110375155084823796267544457558322954309853348127128143246142873419052443075807615744011893066513 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G031082F00AtanShifted : QI := ⟨((105237997318571056086052065920398370626708877536789623040823788130170390033872008790440628182271129064794769038527582093035352014669237275066849958273397699823 : Rat) / (455 * 2 ^ 520)), ((105237997319991596411889324784276176119405375668477604032078756110375155084823796267544457558322954309853348127128143246142873419052443075807615744011893066513 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G031082F00AtanPositive : QI := ⟨((44783396978656262531406963688567679643710211018232009468552867919228972174377869378748867652176288319221545697296905880142917176412880743822625379736795140876616166226656243 : Rat) / (8678436279296875 * 2 ^ 520)), ((44783396978683357188039310150860853892281385836092480541243811649280351854136665873460312215987908249571811022458896345486281814905293602342331954121258890743612987767129101 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS002G031082F00AtanValue : QI := ⟨((1653018200981 : Rat) / 1099511627776), ((1653018200983 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7e688b98ca37898b : q11EdgeS002G031082F00AtanSeries.lo = N3.frac (105237997318571056086052065920398370626708877536789623040823788130170390033872008790440628182271129064794769038527582093035352014669237275066849958273397699823) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_20dcd38592635eb0 : q11EdgeS002G031082F00AtanSeries.hi = N3.frac (105237997319991596411889324784276176119405375668477604032078756110375155084823796267544457558322954309853348127128143246142873419052443075807615744011893066513) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F00AtanSeries_exact : atser q11EdgeS002G031082F00AtanRatio = q11EdgeS002G031082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G031082F00AtanRatio q11EdgeS002G031082F00AtanDown q11EdgeS002G031082F00AtanUp q11EdgeS002G031082F00AtanH0 q11EdgeS002G031082F00AtanP6 q11EdgeS002G031082F00AtanSeries
    q11EdgeS002G031082F00AtanDown_exact q11EdgeS002G031082F00AtanUp_exact q11EdgeS002G031082F00AtanH0_exact q11EdgeS002G031082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F00AtanDown = N3.frac (74202971403) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G031082F00AtanUp = N3.frac (18550742851) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G031082F00AtanH0 = N3.frac (90241908770277581885348077916725925693412348501259058427349496650877926771897481596762254217516654102641092949729221668127) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_41628e74e51e761f
  have hBridge7 : q11EdgeS002G031082F00AtanP6 = N3.frac (27864776214636870260673646179372947527306168424519119243689037036934084490288203384150971379635155467290947064084026096313858321041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aafa90b894d41890
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (74202971403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74202971403 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G031082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (74202971403 : Int) * (90241908770277581885348077916725925693412348501259058427349496650877926771897481596762254217516654102641092949729221668127 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (6696217775833042305010474250355829679616979441325995821979320853071539075099036930972268327092204426054519646921422352033475737572181 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanH0) = N3.frac (6696217775833042305010474250355829679616979441325995821979320853071539075099036930972268327092204426054519646921422352033475737572181) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (74202971403 : Int) * (27864776214636870260673646179372947527306168424519119243689037036934084490288203384150971379635155467290947064084026096313858321041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2067649192605694273982187722963751033840519177230093769266204603476227726228841386942402352717738897712849246877013796813882952708798916190523 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanP6) = N3.frac (2067649192605694273982187722963751033840519177230093769266204603476227726228841386942402352717738897712849246877013796813882952708798916190523) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2067649192605694273982187722963751033840519177230093769266204603476227726228841386942402352717738897712849246877013796813882952708798916190523 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2067649192605694273982187722963751033840519177230093769266204603476227726228841386942402352717738897712849246877013796813882952708798916190523 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanP6) / (13 : Rat)) = N3.frac (2067649192605694273982187722963751033840519177230093769266204603476227726228841386942402352717738897712849246877013796813882952708798916190523) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((6696217775833042305010474250355829679616979441325995821979320853071539075099036930972268327092204426054519646921422352033475737572181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2067649192605694273982187722963751033840519177230093769266204603476227726228841386942402352717738897712849246877013796813882952708798916190523 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (105237997318571056086052065920398370626708877536789623040823788130170390033872008790440628182271129064794769038527582093035352014669237275066849958273397699823 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanH0) - ((q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanP6) / (13 : Rat))) = N3.frac (105237997318571056086052065920398370626708877536789623040823788130170390033872008790440628182271129064794769038527582093035352014669237275066849958273397699823) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((6696217775833042305010474250355829679616979441325995821979320853071539075099036930972268327092204426054519646921422352033475737572181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2067649192605694273982187722963751033840519177230093769266204603476227726228841386942402352717738897712849246877013796813882952708798916190523 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (105237997318571200821495548318997549379849484999361991877166194236734238668194252126381464201168215032959459280250421992482633405635014246873539574197531036433 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanH0) + ((q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanP6) / (13 : Rat))) = N3.frac (105237997318571200821495548318997549379849484999361991877166194236734238668194252126381464201168215032959459280250421992482633405635014246873539574197531036433) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18550742851 : Int) * 1099511627776 - (74202971403 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G031082F00AtanUp - q11EdgeS002G031082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((105237997318571200821495548318997549379849484999361991877166194236734238668194252126381464201168215032959459280250421992482633405635014246873539574197531036433 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (105237997319991596411889324784276176119405375668477604032078756110375155084823796267544457558322954309853348127128143246142873419052443075807615744011893066513 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanH0) + ((q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G031082F00AtanUp - q11EdgeS002G031082F00AtanDown)) = N3.frac (105237997319991596411889324784276176119405375668477604032078756110375155084823796267544457558322954309853348127128143246142873419052443075807615744011893066513) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G031082F00AtanSeries.lo = N3.frac (105237997318571056086052065920398370626708877536789623040823788130170390033872008790440628182271129064794769038527582093035352014669237275066849958273397699823) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e688b98ca37898b
  have hBridge52 : q11EdgeS002G031082F00AtanSeries.hi = N3.frac (105237997319991596411889324784276176119405375668477604032078756110375155084823796267544457558322954309853348127128143246142873419052443075807615744011893066513) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20dcd38592635eb0
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (105237997318571056086052065920398370626708877536789623040823788130170390033872008790440628182271129064794769038527582093035352014669237275066849958273397699823 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (105237997318571056086052065920398370626708877536789623040823788130170390033872008790440628182271129064794769038527582093035352014669237275066849958273397699823 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanH0) - ((q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanP6) / (13 : Rat))) = q11EdgeS002G031082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (105237997319991596411889324784276176119405375668477604032078756110375155084823796267544457558322954309853348127128143246142873419052443075807615744011893066513 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (105237997319991596411889324784276176119405375668477604032078756110375155084823796267544457558322954309853348127128143246142873419052443075807615744011893066513 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanH0) + ((q11EdgeS002G031082F00AtanDown * q11EdgeS002G031082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G031082F00AtanUp - q11EdgeS002G031082F00AtanDown)) = q11EdgeS002G031082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_830e2cac1fc4b381 : q11EdgeS002G031082F00AtanShifted.lo = N3.frac (105237997318571056086052065920398370626708877536789623040823788130170390033872008790440628182271129064794769038527582093035352014669237275066849958273397699823) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e336d5a38d9cd7a : q11EdgeS002G031082F00AtanShifted.hi = N3.frac (105237997319991596411889324784276176119405375668477604032078756110375155084823796267544457558322954309853348127128143246142873419052443075807615744011893066513) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F00AtanShifted_exact : atanS q11EdgeS002G031082F00AtanReduced = q11EdgeS002G031082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G031082F00AtanReduced q11EdgeS002G031082F00AtanRatio q11EdgeS002G031082F00AtanIndex q11EdgeS002G031082F00AtanSeries q11EdgeS002G031082F00AtanShifted
    q11EdgeS002G031082F00AtanIndex_exact q11EdgeS002G031082F00AtanRatio_exact q11EdgeS002G031082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F00AtanSeries.lo = N3.frac (105237997318571056086052065920398370626708877536789623040823788130170390033872008790440628182271129064794769038527582093035352014669237275066849958273397699823) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e688b98ca37898b
  have hBridge5 : q11EdgeS002G031082F00AtanSeries.hi = N3.frac (105237997319991596411889324784276176119405375668477604032078756110375155084823796267544457558322954309853348127128143246142873419052443075807615744011893066513) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20dcd38592635eb0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (105237997318571056086052065920398370626708877536789623040823788130170390033872008790440628182271129064794769038527582093035352014669237275066849958273397699823 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (105237997318571056086052065920398370626708877536789623040823788130170390033872008790440628182271129064794769038527582093035352014669237275066849958273397699823 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G031082F00AtanSeries.lo) = N3.frac (105237997318571056086052065920398370626708877536789623040823788130170390033872008790440628182271129064794769038527582093035352014669237275066849958273397699823) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (105237997319991596411889324784276176119405375668477604032078756110375155084823796267544457558322954309853348127128143246142873419052443075807615744011893066513 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (105237997319991596411889324784276176119405375668477604032078756110375155084823796267544457558322954309853348127128143246142873419052443075807615744011893066513 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G031082F00AtanSeries.hi) = N3.frac (105237997319991596411889324784276176119405375668477604032078756110375155084823796267544457558322954309853348127128143246142873419052443075807615744011893066513) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G031082F00AtanShifted.lo = N3.frac (105237997318571056086052065920398370626708877536789623040823788130170390033872008790440628182271129064794769038527582093035352014669237275066849958273397699823) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_830e2cac1fc4b381
  have hBridge17 : q11EdgeS002G031082F00AtanShifted.hi = N3.frac (105237997319991596411889324784276176119405375668477604032078756110375155084823796267544457558322954309853348127128143246142873419052443075807615744011893066513) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e336d5a38d9cd7a
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (105237997318571056086052065920398370626708877536789623040823788130170390033872008790440628182271129064794769038527582093035352014669237275066849958273397699823 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (105237997318571056086052065920398370626708877536789623040823788130170390033872008790440628182271129064794769038527582093035352014669237275066849958273397699823 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G031082F00AtanSeries.lo) = q11EdgeS002G031082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (105237997319991596411889324784276176119405375668477604032078756110375155084823796267544457558322954309853348127128143246142873419052443075807615744011893066513 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (105237997319991596411889324784276176119405375668477604032078756110375155084823796267544457558322954309853348127128143246142873419052443075807615744011893066513 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G031082F00AtanSeries.hi) = q11EdgeS002G031082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G031082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_856bf5f6e88bd5aa : q11EdgeS002G031082F00AtanPositive.lo = N3.frac (44783396978656262531406963688567679643710211018232009468552867919228972174377869378748867652176288319221545697296905880142917176412880743822625379736795140876616166226656243) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c6af0cad8cfd823 : q11EdgeS002G031082F00AtanPositive.hi = N3.frac (44783396978683357188039310150860853892281385836092480541243811649280351854136665873460312215987908249571811022458896345486281814905293602342331954121258890743612987767129101) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F00AtanPositive_exact : atanP q11EdgeS002G031082F00AtanMagnitude = q11EdgeS002G031082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G031082F00AtanMagnitude q11EdgeS002G031082F00AtanReduced q11EdgeS002G031082F00AtanShifted q11EdgeS002G031082F00AtanPositive
    q11EdgeS002G031082F00AtanReduced_exact q11EdgeS002G031082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F00AtanMagnitude = N3.frac (7757255501662764623) (523515526000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (523515526000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523515525999999999 rfl
  have hInt7 : (1 : Int) * 523515526000000000 < (7757255501662764623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7233739975662764622 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G031082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G031082F00AtanShifted.lo = N3.frac (105237997318571056086052065920398370626708877536789623040823788130170390033872008790440628182271129064794769038527582093035352014669237275066849958273397699823) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_830e2cac1fc4b381
  have hBridge24 : q11EdgeS002G031082F00AtanShifted.hi = N3.frac (105237997319991596411889324784276176119405375668477604032078756110375155084823796267544457558322954309853348127128143246142873419052443075807615744011893066513) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e336d5a38d9cd7a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (105237997319991596411889324784276176119405375668477604032078756110375155084823796267544457558322954309853348127128143246142873419052443075807615744011893066513 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (44783396978656262531406963688567679643710211018232009468552867919228972174377869378748867652176288319221545697296905880142917176412880743822625379736795140876616166226656243 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082F00AtanShifted.hi) = N3.frac (44783396978656262531406963688567679643710211018232009468552867919228972174377869378748867652176288319221545697296905880142917176412880743822625379736795140876616166226656243) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (105237997318571056086052065920398370626708877536789623040823788130170390033872008790440628182271129064794769038527582093035352014669237275066849958273397699823 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (44783396978683357188039310150860853892281385836092480541243811649280351854136665873460312215987908249571811022458896345486281814905293602342331954121258890743612987767129101 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082F00AtanShifted.lo) = N3.frac (44783396978683357188039310150860853892281385836092480541243811649280351854136665873460312215987908249571811022458896345486281814905293602342331954121258890743612987767129101) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G031082F00AtanPositive.lo = N3.frac (44783396978656262531406963688567679643710211018232009468552867919228972174377869378748867652176288319221545697296905880142917176412880743822625379736795140876616166226656243) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_856bf5f6e88bd5aa
  have hBridge46 : q11EdgeS002G031082F00AtanPositive.hi = N3.frac (44783396978683357188039310150860853892281385836092480541243811649280351854136665873460312215987908249571811022458896345486281814905293602342331954121258890743612987767129101) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c6af0cad8cfd823
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (44783396978656262531406963688567679643710211018232009468552867919228972174377869378748867652176288319221545697296905880142917176412880743822625379736795140876616166226656243 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (44783396978656262531406963688567679643710211018232009468552867919228972174377869378748867652176288319221545697296905880142917176412880743822625379736795140876616166226656243 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082F00AtanShifted.hi) = q11EdgeS002G031082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (44783396978683357188039310150860853892281385836092480541243811649280351854136665873460312215987908249571811022458896345486281814905293602342331954121258890743612987767129101 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (44783396978683357188039310150860853892281385836092480541243811649280351854136665873460312215987908249571811022458896345486281814905293602342331954121258890743612987767129101 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082F00AtanShifted.lo) = q11EdgeS002G031082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G031082F00AtanValue_exact : atanI q11EdgeS002G031082F00AtanArgument = q11EdgeS002G031082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G031082F00AtanArgument q11EdgeS002G031082F00AtanMagnitude q11EdgeS002G031082F00AtanPositive q11EdgeS002G031082F00AtanValue
    q11EdgeS002G031082F00AtanMagnitude_exact q11EdgeS002G031082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F00AtanArgument = N3.frac (7757255501662764623) (523515526000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (523515526000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523515525999999999 rfl
  have hInt7 : (0 : Int) * 523515526000000000 ≤ (7757255501662764623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7757255501662764623 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G031082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082F00AtanPositive.lo = N3.frac (44783396978656262531406963688567679643710211018232009468552867919228972174377869378748867652176288319221545697296905880142917176412880743822625379736795140876616166226656243) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_856bf5f6e88bd5aa
  have hBridge10 : q11EdgeS002G031082F00AtanPositive.hi = N3.frac (44783396978683357188039310150860853892281385836092480541243811649280351854136665873460312215987908249571811022458896345486281814905293602342331954121258890743612987767129101) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c6af0cad8cfd823
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1653018200981 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (44783396978656262531406963688567679643710211018232009468552867919228972174377869378748867652176288319221545697296905880142917176412880743822625379736795140876616166226656243 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10647639018105919856645510089468675486282799930016837759429426841228667734309638676062598217307718999387366928154025546291910918125792737474695890456986902627401502522605568 rfl
  have hInt13 : (44783396978656262531406963688567679643710211018232009468552867919228972174377869378748867652176288319221545697296905880142917176412880743822625379736795140876616166226656243 : Int) * 1099511627776 < ((1653018200981 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19140215513748971160474516151662476798888642688975051824868524608446149812972899773375159622858008830685701897406771099891966116441764339310593710606334697372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS002G031082F00AtanPositive.lo) = N3.frac (1653018200981) 1099511627776 := root129_rdn_cert (1653018200981 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1653018200983 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (44783396978683357188039310150860853892281385836092480541243811649280351854136665873460312215987908249571811022458896345486281814905293602342331954121258890743612987767129101 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10650674504114081969888507628835589379538224091605309377545075197757783141930487999525373020005964671664365536467797329618682580394001036039969150520244055210893466849509375 rfl
  have hInt17 : (44783396978683357188039310150860853892281385836092480541243811649280351854136665873460312215987908249571811022458896345486281814905293602342331954121258890743612987767129101 : Int) * 1099511627776 ≤ (1653018200983 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19137180027740809047231518612295562905633218527386580206752876251917034405352050449912384820159763158408703289092999316565194454173556040745320450543077544789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS002G031082F00AtanPositive.hi) = N3.frac (1653018200983) 1099511627776 := root129_rup_cert (1653018200983 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G031082F00AtanValue.lo = N3.frac (1653018200981) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G031082F00AtanValue.hi = N3.frac (1653018200983) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1653018200981 : Int) * 1099511627776 = (1653018200981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G031082F00AtanPositive.lo) = q11EdgeS002G031082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1653018200983 : Int) * 1099511627776 = (1653018200983 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G031082F00AtanPositive.hi) = q11EdgeS002G031082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G031082F00 : EV := ⟨⟨((260692526671 : Rat) / 549755813888), ((521385053345 : Rat) / 1099511627776)⟩, ⟨((1168504808957 : Rat) / 1099511627776), ((2337009617915 : Rat) / 2199023255552)⟩, ⟨((1653018200981 : Rat) / 1099511627776), ((1653018200983 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G031082F00AtU_exact : edge q11EdgeS002G031082F00U q11EdgeS002G031082Y = q11EdgeS002G031082F00 := by
  refine q11Edge082_exact q11EdgeS002G031082F00U q11EdgeS002G031082Y q11EdgeS002G031082F00LogArgument q11EdgeS002G031082F00AtanArgument q11EdgeS002G031082F00LogValue q11EdgeS002G031082F00AtanValue q11EdgeS002G031082F00
    q11EdgeS002G031082F00LogArgument_exact q11EdgeS002G031082F00AtanArgument_exact q11EdgeS002G031082F00LogValue_exact q11EdgeS002G031082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F00U = N3.frac (23271766504988293869) (8058795039989405000) := rfl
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
  have hInt18 : (0 : Int) * 8058795039989405000 ≤ (23271766504988293869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23271766504988293869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G031082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1611759007997881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1611759007997880 rfl
  have hInt22 : (0 : Int) * 1611759007997881 ≤ (314109315600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314109315600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G031082F00LogValue.lo = N3.frac (1168504808957) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G031082F00LogValue.hi = N3.frac (2337009617915) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1168504808957 : Int) * (1099511627776 : Int) = (1168504808957 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F00LogValue.lo) = N3.frac (1168504808957) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2337009617915 : Int) * (2199023255552 : Int) = (2337009617915 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F00LogValue.hi) = N3.frac (2337009617915) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G031082F00AtanValue.lo = N3.frac (1653018200981) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G031082F00AtanValue.hi = N3.frac (1653018200983) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1168504808957 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (68993181181 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F00LogValue.lo) - (1 : Rat)) = N3.frac (68993181181) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8860738852331905705343713280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (23271766504988293869 : Int) * (68993181181 : Int) * (8860738852331905705343713280000 : Int) = (1605593202880584499187988479289 : Int) * 8058795039989405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F00LogValue.lo) - (1 : Rat))) = N3.frac (1605593202880584499187988479289) (8860738852331905705343713280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (314109315600000 : Int) * (1653018200981 : Int) * (13844904456768602664599552 : Int) = (4056471998316290301590625 : Int) * 1611759007997881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G031082Y * q11EdgeS002G031082F00AtanValue.lo) = N3.frac (4056471998316290301590625) (13844904456768602664599552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8860738852331905705343713280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8860738852331905705343713280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1605593202880584499187988479289 : Int) * 13844904456768602664599552 + (4056471998316290301590625 : Int) * 8860738852331905705343713280000) * (8860738852331905705343713280000 : Int) = (4201735281803010292205988479289 : Int) * 8860738852331905705343713280000 * 13844904456768602664599552 := rfl
  have hBridge57 : ((q11EdgeS002G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F00AtanValue.lo)) = N3.frac (4201735281803010292205988479289) (8860738852331905705343713280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2337009617915 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (137986362363 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F00LogValue.hi) - (1 : Rat)) = N3.frac (137986362363) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (23271766504988293869 : Int) * (137986362363 : Int) * (17721477704663811410687426560000 : Int) = (3211186405784440764880965252447 : Int) * 8058795039989405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F00LogValue.hi) - (1 : Rat))) = N3.frac (3211186405784440764880965252447) (17721477704663811410687426560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (314109315600000 : Int) * (1653018200983 : Int) * (13844904456768602664599552 : Int) = (4056471998321198259646875 : Int) * 1611759007997881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G031082Y * q11EdgeS002G031082F00AtanValue.hi) = N3.frac (4056471998321198259646875) (13844904456768602664599552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3211186405784440764880965252447 : Int) * 13844904456768602664599552 + (4056471998321198259646875 : Int) * 17721477704663811410687426560000) * (17721477704663811410687426560000 : Int) = (8403470563635574537228965252447 : Int) * 17721477704663811410687426560000 * 13844904456768602664599552 := rfl
  have hBridge77 : ((q11EdgeS002G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F00AtanValue.hi)) = N3.frac (8403470563635574537228965252447) (17721477704663811410687426560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8860738852331905705343713280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (521385053342 : Int) * 8860738852331905705343713280000 ≤ (4201735281803010292205988479289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6475401291141715820997471371264 rfl
  have hInt80 : (4201735281803010292205988479289 : Int) * 1099511627776 < ((521385053342 : Int)+1) * 8860738852331905705343713280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2385337561190189884346241908735 rfl
  have hBridge81 : (rdn ((q11EdgeS002G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F00AtanValue.lo))) = N3.frac (521385053342) 1099511627776 := root129_rdn_cert (521385053342 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17721477704663811410687426560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((521385053345 : Int)-1) * 17721477704663811410687426560000 < (8403470563635574537228965252447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10002761941977708438461320527871 rfl
  have hInt84 : (8403470563635574537228965252447 : Int) * 1099511627776 ≤ (521385053345 : Int) * 17721477704663811410687426560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7718715762686102972226106032128 rfl
  have hBridge85 : (rup ((q11EdgeS002G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F00AtanValue.hi))) = N3.frac (521385053345) 1099511627776 := root129_rup_cert (521385053345 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G031082F00.g.lo = N3.frac (260692526671) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (521385053342 : Int) * 549755813888 = (260692526671 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F00AtanValue.lo))) = q11EdgeS002G031082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G031082F00.g.hi = N3.frac (521385053345) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (521385053345 : Int) * 1099511627776 = (521385053345 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F00AtanValue.hi))) = q11EdgeS002G031082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G031082F00.l.lo = N3.frac (1168504808957) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1168504808957 : Int) * 1099511627776 = (1168504808957 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F00LogValue.lo) = q11EdgeS002G031082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G031082F00.l.hi = N3.frac (2337009617915) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2337009617915 : Int) * 2199023255552 = (2337009617915 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F00LogValue.hi) = q11EdgeS002G031082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G031082F00.a.lo = N3.frac (1653018200981) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1653018200981 : Int) * 1099511627776 = (1653018200981 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G031082F00AtanValue.lo = q11EdgeS002G031082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G031082F00.a.hi = N3.frac (1653018200983) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1653018200983 : Int) * 1099511627776 = (1653018200983 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G031082F00AtanValue.hi = q11EdgeS002G031082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G031082F00_exact : edge (q11EdgeS002G031082X + frequencyEdge 0) q11EdgeS002G031082Y = q11EdgeS002G031082F00 := by
  rw [q11EdgeS002G031082F00U_exact]
  exact q11EdgeS002G031082F00AtU_exact

end Li2Lean.P0.Q11Data
end
