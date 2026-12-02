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
def q11EdgeS002G031082F01U : Rat := ((31330561544977698869 : Rat) / 8058795039989405000)
def q11EdgeS002G031082F01LogArgument : Rat := ((984070703277302883194363282550443879161 : Rat) / 64944177496557835733102512254025000000)
def q11EdgeS002G031082F01AtanArgument : Rat := ((31330561544977698869 : Rat) / 1570546578000000000)
theorem q11EdgeS002G031082F01U_exact : q11EdgeS002G031082X + frequencyEdge 1 = q11EdgeS002G031082F01U := by
  have hBridge1 : q11EdgeS002G031082X = N3.frac (19242368984993591369) (8058795039989405000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19242368984993591369 : Int) * 2 + (3 : Int) * 8058795039989405000) * (8058795039989405000 : Int) = (31330561544977698869 : Int) * 8058795039989405000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G031082X + frequencyEdge 1) = N3.frac (31330561544977698869) (8058795039989405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G031082F01U = N3.frac (31330561544977698869) (8058795039989405000) := rfl
  have hInt9 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31330561544977698869 : Int) * 8058795039989405000 = (31330561544977698869 : Int) * 8058795039989405000 := rfl
  have hBridge12 : (q11EdgeS002G031082X + frequencyEdge 1) = q11EdgeS002G031082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G031082F01LogArgument_exact : q11EdgeS002G031082F01U ^ 2 + q11EdgeS002G031082Y ^ 2 = q11EdgeS002G031082F01LogArgument := by
  have hBridge1 : q11EdgeS002G031082F01U = N3.frac (31330561544977698869) (8058795039989405000) := rfl
  have hInt2 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31330561544977698869 : Int) * (31330561544977698869 : Int) * (64944177496557835733102512254025000000 : Int) = (981604086723635373110363282550443879161 : Int) * 8058795039989405000 * 8058795039989405000 := rfl
  have hBridge6 : (q11EdgeS002G031082F01U * q11EdgeS002G031082F01U) = N3.frac (981604086723635373110363282550443879161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F01U ^ 2) = (q11EdgeS002G031082F01U * q11EdgeS002G031082F01U) := pow_two q11EdgeS002G031082F01U
  have hBridge8 : (q11EdgeS002G031082F01U ^ 2) = N3.frac (981604086723635373110363282550443879161) (64944177496557835733102512254025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((981604086723635373110363282550443879161 : Int) * 2597767099862313429324100490161 + (98664662146700403360000000000 : Int) * 64944177496557835733102512254025000000) * (64944177496557835733102512254025000000 : Int) = (984070703277302883194363282550443879161 : Int) * 64944177496557835733102512254025000000 * 2597767099862313429324100490161 := rfl
  have hBridge21 : ((q11EdgeS002G031082F01U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = N3.frac (984070703277302883194363282550443879161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G031082F01LogArgument = N3.frac (984070703277302883194363282550443879161) (64944177496557835733102512254025000000) := rfl
  have hInt23 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (984070703277302883194363282550443879161 : Int) * 64944177496557835733102512254025000000 = (984070703277302883194363282550443879161 : Int) * 64944177496557835733102512254025000000 := rfl
  have hBridge26 : ((q11EdgeS002G031082F01U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = q11EdgeS002G031082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G031082F01AtanArgument_exact : q11EdgeS002G031082F01U / q11EdgeS002G031082Y = q11EdgeS002G031082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G031082F01U = N3.frac (31330561544977698869) (8058795039989405000) := rfl
  have hBridge2 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (314109315600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31330561544977698869 : Int) * 1611759007997881 * (1570546578000000000 : Int) = (31330561544977698869 : Int) * 8058795039989405000 * (314109315600000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G031082F01U / q11EdgeS002G031082Y) = N3.frac (31330561544977698869) (1570546578000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G031082F01AtanArgument = N3.frac (31330561544977698869) (1570546578000000000) := rfl
  have hInt10 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31330561544977698869 : Int) * 1570546578000000000 = (31330561544977698869 : Int) * 1570546578000000000 := rfl
  have hBridge13 : (q11EdgeS002G031082F01U / q11EdgeS002G031082Y) = q11EdgeS002G031082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G031082F01LogK : Int := 4
def q11EdgeS002G031082F01LogDown : Rat := ((1041276160653 : Rat) / 1099511627776)
def q11EdgeS002G031082F01LogUp : Rat := ((520638080327 : Rat) / 549755813888)
def q11EdgeS002G031082F01LogY : Rat := ((-58235467123 : Rat) / 2140787788429)
theorem q11EdgeS002G031082F01LogK_exact : logRed q11EdgeS002G031082F01LogArgument = q11EdgeS002G031082F01LogK := by
  have hBridge1 : q11EdgeS002G031082F01LogArgument = N3.frac (984070703277302883194363282550443879161) (64944177496557835733102512254025000000) := rfl
  have hInt2 : (64944177496557835733102512254025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (27173017611542423870480589461536890441 : Int) * 984070703277302883194363282550443879161 + (-411740845475706728703098558313577661180 : Int) * 64944177496557835733102512254025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G031082F01LogArgument.num = (984070703277302883194363282550443879161 : Int) ∧ q11EdgeS002G031082F01LogArgument.den = (64944177496557835733102512254025000000 : Nat) := N3.canonical hInt2 (27173017611542423870480589461536890441) (-411740845475706728703098558313577661180) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 984070703277302883194363282550443879161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (984070703277302883194363282550443879161 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 984070703277302883194363282550443879161 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64944177496557835733102512254025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64944177496557835733102512254025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64944177496557835733102512254025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1039106839944925371729640196064400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (984070703277302883194363282550443879161 : Int) * 1 * (1039106839944925371729640196064400000000 : Int) = (984070703277302883194363282550443879161 : Int) * 64944177496557835733102512254025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G031082F01LogArgument / pow2z (4 : Int)) = N3.frac (984070703277302883194363282550443879161) (1039106839944925371729640196064400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1039106839944925371729640196064400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1039106839944925371729640196064399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (984070703277302883194363282550443879161 : Int) * 3 ≤ (4 : Int) * 1039106839944925371729640196064400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1204215249947792837335470936606268362517 rfl
  have hBridge42 : (q11EdgeS002G031082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1039106839944925371729640196064400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1039106839944925371729640196064399999999 rfl
  have hInt45 : (2 : Int) * 1039106839944925371729640196064400000000 ≤ (984070703277302883194363282550443879161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 873998429942057906123809455522531637483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G031082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 125 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G031082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G031082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 984070703277302883194363282550443879161 : Int) - (Nat.log2 64944177496557835733102512254025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G031082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G031082F01LogDown_exact : rdn (q11EdgeS002G031082F01LogArgument / pow2z q11EdgeS002G031082F01LogK) = q11EdgeS002G031082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G031082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G031082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F01LogArgument = N3.frac (984070703277302883194363282550443879161) (64944177496557835733102512254025000000) := rfl
  have hInt10 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1039106839944925371729640196064400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (984070703277302883194363282550443879161 : Int) * 1 * (1039106839944925371729640196064400000000 : Int) = (984070703277302883194363282550443879161 : Int) * 64944177496557835733102512254025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F01LogArgument / pow2z q11EdgeS002G031082F01LogK) = N3.frac (984070703277302883194363282550443879161) (1039106839944925371729640196064400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1039106839944925371729640196064400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1041276160653 : Int) * 1039106839944925371729640196064400000000 ≤ (984070703277302883194363282550443879161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 977121970763798105884573673593755175936 rfl
  have hInt18 : (984070703277302883194363282550443879161 : Int) * 1099511627776 < ((1041276160653 : Int)+1) * 1039106839944925371729640196064400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61984869181127265845066522470644824063 rfl
  have hBridge19 : (rdn (q11EdgeS002G031082F01LogArgument / pow2z q11EdgeS002G031082F01LogK)) = N3.frac (1041276160653) 1099511627776 := root129_rdn_cert (1041276160653 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082F01LogDown = N3.frac (1041276160653) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1041276160653 : Int) * 1099511627776 = (1041276160653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G031082F01LogArgument / pow2z q11EdgeS002G031082F01LogK)) = q11EdgeS002G031082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082F01LogUp_exact : rup (q11EdgeS002G031082F01LogArgument / pow2z q11EdgeS002G031082F01LogK) = q11EdgeS002G031082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G031082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G031082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F01LogArgument = N3.frac (984070703277302883194363282550443879161) (64944177496557835733102512254025000000) := rfl
  have hInt10 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1039106839944925371729640196064400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (984070703277302883194363282550443879161 : Int) * 1 * (1039106839944925371729640196064400000000 : Int) = (984070703277302883194363282550443879161 : Int) * 64944177496557835733102512254025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F01LogArgument / pow2z q11EdgeS002G031082F01LogK) = N3.frac (984070703277302883194363282550443879161) (1039106839944925371729640196064400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1039106839944925371729640196064400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1041276160654 : Int)-1) * 1039106839944925371729640196064400000000 < (984070703277302883194363282550443879161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 977121970763798105884573673593755175935 rfl
  have hInt18 : (984070703277302883194363282550443879161 : Int) * 1099511627776 ≤ (1041276160654 : Int) * 1039106839944925371729640196064400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61984869181127265845066522470644824064 rfl
  have hBridge19 : (rup (q11EdgeS002G031082F01LogArgument / pow2z q11EdgeS002G031082F01LogK)) = N3.frac (1041276160654) 1099511627776 := root129_rup_cert (1041276160654 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082F01LogUp = N3.frac (520638080327) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1041276160654 : Int) * 549755813888 = (520638080327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G031082F01LogArgument / pow2z q11EdgeS002G031082F01LogK)) = q11EdgeS002G031082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082F01LogY_exact : logCoordinate q11EdgeS002G031082F01LogDown = q11EdgeS002G031082F01LogY := by
  have hBridge1 : q11EdgeS002G031082F01LogDown = N3.frac (1041276160653) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1041276160653 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-58235467123 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G031082F01LogDown - (1 : Rat)) = N3.frac (-58235467123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1041276160653 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2140787788429 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G031082F01LogDown + (1 : Rat)) = N3.frac (2140787788429) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-58235467123 : Int) * 1099511627776 * (2140787788429 : Int) = (-58235467123 : Int) * 1099511627776 * (2140787788429 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G031082F01LogDown - (1 : Rat)) / (q11EdgeS002G031082F01LogDown + (1 : Rat))) = N3.frac (-58235467123) (2140787788429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G031082F01LogDown = ((q11EdgeS002G031082F01LogDown - (1 : Rat)) / (q11EdgeS002G031082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G031082F01LogDown = N3.frac (-58235467123) (2140787788429) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G031082F01LogY = N3.frac (-58235467123) (2140787788429) := rfl
  have hInt23 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-58235467123 : Int) * 2140787788429 = (-58235467123 : Int) * 2140787788429 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G031082F01LogDown = q11EdgeS002G031082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G031082F01LogH0 : Rat := ((7007233443200664306205371523162394320500429578056281523269920873176860298454405000118802588656028573674050691515055743820623308 : Rat) / 7005504666322167331672123679638561609187832765315066529264945241078887073327029954690967135918043114177465443205869135577336465)
def q11EdgeS002G031082F01LogH1 : Rat := ((509757728168922111315914258006634346194152941615472027607547650812647426692822922495461978858855244867 : Rat) / 1528594135757031878335074196590286750011212542479258702054894379431788228242660522301453049664888541865)
def q11EdgeS002G031082F01LogH2 : Rat := ((66742823068745099002814397923161153550370884848689116793145075797130071749728 : Rat) / 333537716861943525794481083781152020814023459167700618023167252947790499371265)
def q11EdgeS002G031082F01LogH3 : Rat := ((2080557426330271021220352064789542453169914815977055 : Rat) / 14555519475990014226588129225067278194003523875052933)
def q11EdgeS002G031082F01LogH4 : Rat := ((50443218232633323654242612 : Rat) / 453714263153586157762516059)
def q11EdgeS002G031082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082F01LogP1 : Rat := ((3391369631034013897129 : Rat) / 4582972355086728866288041)
def q11EdgeS002G031082F01LogP2 : Rat := ((11501387974299783556511654323995902194442641 : Rat) / 21003635607489198018164688636460718894665979617681)
def q11EdgeS002G031082F01LogP3 : Rat := ((39005457890780101470825347305667690438945034312294788346465077689 : Rat) / 96259081345438246982534223313463786670713841029639428000914070114802452921)
def q11EdgeS002G031082F01LogP4 : Rat := ((132281925335367678659422051046457914490527927186218808370158140867269753922304639054881 : Rat) / 441152708732188132275634688770645526698762638522152583565626083530097612768444595180794530927817761)
def q11EdgeS002G031082F01LogP5 : Rat := ((448616904317074859424913990978002251593659655720030443787776574579066168493868290674146379970323198119336649 : Rat) / 2021790668491245983166558060501749382160990697060625260971124167699534508896689741613554728980676223427839954749168581696201)
def q11EdgeS002G031082F01LogP6 : Rat := ((1521425745269419682241018854056475985693157311246463801295616755980397261685002283838215166786206260384912944617619922044805580721 : Rat) / 9265810741467697512907117252771912501529905189277033076424973997346369819247188669899832848119044482913135152441272721325513345462600136678421432241)
theorem q11EdgeS002G031082F01LogH6_exact : hsum (q11EdgeS002G031082F01LogY ^ 2) 6 0 = q11EdgeS002G031082F01LogH6 := by
  have hBridge1 : q11EdgeS002G031082F01LogY = N3.frac (-58235467123) (2140787788429) := rfl
  have hInt2 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58235467123 : Int) * (-58235467123 : Int) * (4582972355086728866288041 : Int) = (3391369631034013897129 : Int) * 2140787788429 * 2140787788429 := rfl
  have hBridge6 : (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) = N3.frac (3391369631034013897129) (4582972355086728866288041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F01LogY ^ 2) = (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) := pow_two q11EdgeS002G031082F01LogY
  have hBridge8 : (q11EdgeS002G031082F01LogY ^ 2) = N3.frac (3391369631034013897129) (4582972355086728866288041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G031082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G031082F01LogH5_exact : hsum (q11EdgeS002G031082F01LogY ^ 2) 5 1 = q11EdgeS002G031082F01LogH5 := by
  have hBridge1 : q11EdgeS002G031082F01LogY = N3.frac (-58235467123) (2140787788429) := rfl
  have hInt2 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58235467123 : Int) * (-58235467123 : Int) * (4582972355086728866288041 : Int) = (3391369631034013897129 : Int) * 2140787788429 * 2140787788429 := rfl
  have hBridge6 : (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) = N3.frac (3391369631034013897129) (4582972355086728866288041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F01LogY ^ 2) = (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) := pow_two q11EdgeS002G031082F01LogY
  have hBridge8 : (q11EdgeS002G031082F01LogY ^ 2) = N3.frac (3391369631034013897129) (4582972355086728866288041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3391369631034013897129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4582972355086728866288041 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G031082F01LogY ^ 2) * q11EdgeS002G031082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082F01LogY ^ 2) * q11EdgeS002G031082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082F01LogY ^ 2) * q11EdgeS002G031082F01LogH6)) = q11EdgeS002G031082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F01LogY ^ 2) 5 0 q11EdgeS002G031082F01LogH6 q11EdgeS002G031082F01LogH5 q11EdgeS002G031082F01LogH6_exact hBridge32
theorem q11EdgeS002G031082F01LogH4_exact : hsum (q11EdgeS002G031082F01LogY ^ 2) 4 2 = q11EdgeS002G031082F01LogH4 := by
  have hBridge1 : q11EdgeS002G031082F01LogY = N3.frac (-58235467123) (2140787788429) := rfl
  have hInt2 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58235467123 : Int) * (-58235467123 : Int) * (4582972355086728866288041 : Int) = (3391369631034013897129 : Int) * 2140787788429 * 2140787788429 := rfl
  have hBridge6 : (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) = N3.frac (3391369631034013897129) (4582972355086728866288041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F01LogY ^ 2) = (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) := pow_two q11EdgeS002G031082F01LogY
  have hBridge8 : (q11EdgeS002G031082F01LogY ^ 2) = N3.frac (3391369631034013897129) (4582972355086728866288041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F01LogH4 = N3.frac (50443218232633323654242612) (453714263153586157762516059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50412695905954017529168451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3391369631034013897129 : Int) * (1 : Int) * (50412695905954017529168451 : Int) = (3391369631034013897129 : Int) * 4582972355086728866288041 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G031082F01LogY ^ 2) * q11EdgeS002G031082F01LogH5) = N3.frac (3391369631034013897129) (50412695905954017529168451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50412695905954017529168451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (453714263153586157762516059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50412695905954017529168451 + (3391369631034013897129 : Int) * 9) * (453714263153586157762516059 : Int) = (50443218232633323654242612 : Int) * 9 * 50412695905954017529168451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082F01LogY ^ 2) * q11EdgeS002G031082F01LogH5)) = N3.frac (50443218232633323654242612) (453714263153586157762516059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (453714263153586157762516059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (453714263153586157762516059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50443218232633323654242612 : Int) * 453714263153586157762516059 = (50443218232633323654242612 : Int) * 453714263153586157762516059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082F01LogY ^ 2) * q11EdgeS002G031082F01LogH5)) = q11EdgeS002G031082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F01LogY ^ 2) 4 1 q11EdgeS002G031082F01LogH5 q11EdgeS002G031082F01LogH4 q11EdgeS002G031082F01LogH5_exact hBridge32
theorem q11EdgeS002G031082F01LogH3_exact : hsum (q11EdgeS002G031082F01LogY ^ 2) 3 3 = q11EdgeS002G031082F01LogH3 := by
  have hBridge1 : q11EdgeS002G031082F01LogY = N3.frac (-58235467123) (2140787788429) := rfl
  have hInt2 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58235467123 : Int) * (-58235467123 : Int) * (4582972355086728866288041 : Int) = (3391369631034013897129 : Int) * 2140787788429 * 2140787788429 := rfl
  have hBridge6 : (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) = N3.frac (3391369631034013897129) (4582972355086728866288041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F01LogY ^ 2) = (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) := pow_two q11EdgeS002G031082F01LogY
  have hBridge8 : (q11EdgeS002G031082F01LogY ^ 2) = N3.frac (3391369631034013897129) (4582972355086728866288041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F01LogH3 = N3.frac (2080557426330271021220352064789542453169914815977055) (14555519475990014226588129225067278194003523875052933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F01LogH4 = N3.frac (50443218232633323654242612) (453714263153586157762516059) := rfl
  have hInt19 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (453714263153586157762516059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2079359925141430603798304175009611170571931982150419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3391369631034013897129 : Int) * (50443218232633323654242612 : Int) * (2079359925141430603798304175009611170571931982150419 : Int) = (171071598405773917435412825704468942568976260948 : Int) * 4582972355086728866288041 * 453714263153586157762516059 := rfl
  have hBridge23 : ((q11EdgeS002G031082F01LogY ^ 2) * q11EdgeS002G031082F01LogH4) = N3.frac (171071598405773917435412825704468942568976260948) (2079359925141430603798304175009611170571931982150419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2079359925141430603798304175009611170571931982150419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14555519475990014226588129225067278194003523875052933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2079359925141430603798304175009611170571931982150419 + (171071598405773917435412825704468942568976260948 : Int) * 7) * (14555519475990014226588129225067278194003523875052933 : Int) = (2080557426330271021220352064789542453169914815977055 : Int) * 7 * 2079359925141430603798304175009611170571931982150419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082F01LogY ^ 2) * q11EdgeS002G031082F01LogH4)) = N3.frac (2080557426330271021220352064789542453169914815977055) (14555519475990014226588129225067278194003523875052933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14555519475990014226588129225067278194003523875052933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14555519475990014226588129225067278194003523875052933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2080557426330271021220352064789542453169914815977055 : Int) * 14555519475990014226588129225067278194003523875052933 = (2080557426330271021220352064789542453169914815977055 : Int) * 14555519475990014226588129225067278194003523875052933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082F01LogY ^ 2) * q11EdgeS002G031082F01LogH4)) = q11EdgeS002G031082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F01LogY ^ 2) 3 2 q11EdgeS002G031082F01LogH4 q11EdgeS002G031082F01LogH3 q11EdgeS002G031082F01LogH4_exact hBridge32
theorem q11EdgeS002G031082F01LogH2_exact : hsum (q11EdgeS002G031082F01LogY ^ 2) 2 4 = q11EdgeS002G031082F01LogH2 := by
  have hBridge1 : q11EdgeS002G031082F01LogY = N3.frac (-58235467123) (2140787788429) := rfl
  have hInt2 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58235467123 : Int) * (-58235467123 : Int) * (4582972355086728866288041 : Int) = (3391369631034013897129 : Int) * 2140787788429 * 2140787788429 := rfl
  have hBridge6 : (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) = N3.frac (3391369631034013897129) (4582972355086728866288041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F01LogY ^ 2) = (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) := pow_two q11EdgeS002G031082F01LogY
  have hBridge8 : (q11EdgeS002G031082F01LogY ^ 2) = N3.frac (3391369631034013897129) (4582972355086728866288041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F01LogH2 = N3.frac (66742823068745099002814397923161153550370884848689116793145075797130071749728) (333537716861943525794481083781152020814023459167700618023167252947790499371265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F01LogH3 = N3.frac (2080557426330271021220352064789542453169914815977055) (14555519475990014226588129225067278194003523875052933) := rfl
  have hInt19 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14555519475990014226588129225067278194003523875052933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66707543372388705158896216756230404162804691833540123604633450589558099874253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3391369631034013897129 : Int) * (2080557426330271021220352064789542453169914815977055 : Int) * (66707543372388705158896216756230404162804691833540123604633450589558099874253 : Int) = (7055939271278768783636233386149877513238603029798637702325041514394375095 : Int) * 4582972355086728866288041 * 14555519475990014226588129225067278194003523875052933 := rfl
  have hBridge23 : ((q11EdgeS002G031082F01LogY ^ 2) * q11EdgeS002G031082F01LogH3) = N3.frac (7055939271278768783636233386149877513238603029798637702325041514394375095) (66707543372388705158896216756230404162804691833540123604633450589558099874253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66707543372388705158896216756230404162804691833540123604633450589558099874253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333537716861943525794481083781152020814023459167700618023167252947790499371265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66707543372388705158896216756230404162804691833540123604633450589558099874253 + (7055939271278768783636233386149877513238603029798637702325041514394375095 : Int) * 5) * (333537716861943525794481083781152020814023459167700618023167252947790499371265 : Int) = (66742823068745099002814397923161153550370884848689116793145075797130071749728 : Int) * 5 * 66707543372388705158896216756230404162804691833540123604633450589558099874253 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082F01LogY ^ 2) * q11EdgeS002G031082F01LogH3)) = N3.frac (66742823068745099002814397923161153550370884848689116793145075797130071749728) (333537716861943525794481083781152020814023459167700618023167252947790499371265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333537716861943525794481083781152020814023459167700618023167252947790499371265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333537716861943525794481083781152020814023459167700618023167252947790499371265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66742823068745099002814397923161153550370884848689116793145075797130071749728 : Int) * 333537716861943525794481083781152020814023459167700618023167252947790499371265 = (66742823068745099002814397923161153550370884848689116793145075797130071749728 : Int) * 333537716861943525794481083781152020814023459167700618023167252947790499371265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082F01LogY ^ 2) * q11EdgeS002G031082F01LogH3)) = q11EdgeS002G031082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F01LogY ^ 2) 2 3 q11EdgeS002G031082F01LogH3 q11EdgeS002G031082F01LogH2 q11EdgeS002G031082F01LogH3_exact hBridge32
theorem q11EdgeS002G031082F01LogH1_exact : hsum (q11EdgeS002G031082F01LogY ^ 2) 1 5 = q11EdgeS002G031082F01LogH1 := by
  have hBridge1 : q11EdgeS002G031082F01LogY = N3.frac (-58235467123) (2140787788429) := rfl
  have hInt2 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58235467123 : Int) * (-58235467123 : Int) * (4582972355086728866288041 : Int) = (3391369631034013897129 : Int) * 2140787788429 * 2140787788429 := rfl
  have hBridge6 : (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) = N3.frac (3391369631034013897129) (4582972355086728866288041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F01LogY ^ 2) = (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) := pow_two q11EdgeS002G031082F01LogY
  have hBridge8 : (q11EdgeS002G031082F01LogY ^ 2) = N3.frac (3391369631034013897129) (4582972355086728866288041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F01LogH1 = N3.frac (509757728168922111315914258006634346194152941615472027607547650812647426692822922495461978858855244867) (1528594135757031878335074196590286750011212542479258702054894379431788228242660522301453049664888541865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F01LogH2 = N3.frac (66742823068745099002814397923161153550370884848689116793145075797130071749728) (333537716861943525794481083781152020814023459167700618023167252947790499371265) := rfl
  have hInt19 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333537716861943525794481083781152020814023459167700618023167252947790499371265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1528594135757031878335074196590286750011212542479258702054894379431788228242660522301453049664888541865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3391369631034013897129 : Int) * (66742823068745099002814397923161153550370884848689116793145075797130071749728 : Int) * (1528594135757031878335074196590286750011212542479258702054894379431788228242660522301453049664888541865 : Int) = (226349583244818537556192476538762857082094122385793589249524335384683945269415061644295637225730912 : Int) * 4582972355086728866288041 * 333537716861943525794481083781152020814023459167700618023167252947790499371265 := rfl
  have hBridge23 : ((q11EdgeS002G031082F01LogY ^ 2) * q11EdgeS002G031082F01LogH2) = N3.frac (226349583244818537556192476538762857082094122385793589249524335384683945269415061644295637225730912) (1528594135757031878335074196590286750011212542479258702054894379431788228242660522301453049664888541865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1528594135757031878335074196590286750011212542479258702054894379431788228242660522301453049664888541865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1528594135757031878335074196590286750011212542479258702054894379431788228242660522301453049664888541865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1528594135757031878335074196590286750011212542479258702054894379431788228242660522301453049664888541865 + (226349583244818537556192476538762857082094122385793589249524335384683945269415061644295637225730912 : Int) * 3) * (1528594135757031878335074196590286750011212542479258702054894379431788228242660522301453049664888541865 : Int) = (509757728168922111315914258006634346194152941615472027607547650812647426692822922495461978858855244867 : Int) * 3 * 1528594135757031878335074196590286750011212542479258702054894379431788228242660522301453049664888541865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082F01LogY ^ 2) * q11EdgeS002G031082F01LogH2)) = N3.frac (509757728168922111315914258006634346194152941615472027607547650812647426692822922495461978858855244867) (1528594135757031878335074196590286750011212542479258702054894379431788228242660522301453049664888541865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1528594135757031878335074196590286750011212542479258702054894379431788228242660522301453049664888541865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1528594135757031878335074196590286750011212542479258702054894379431788228242660522301453049664888541865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (509757728168922111315914258006634346194152941615472027607547650812647426692822922495461978858855244867 : Int) * 1528594135757031878335074196590286750011212542479258702054894379431788228242660522301453049664888541865 = (509757728168922111315914258006634346194152941615472027607547650812647426692822922495461978858855244867 : Int) * 1528594135757031878335074196590286750011212542479258702054894379431788228242660522301453049664888541865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082F01LogY ^ 2) * q11EdgeS002G031082F01LogH2)) = q11EdgeS002G031082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F01LogY ^ 2) 1 4 q11EdgeS002G031082F01LogH2 q11EdgeS002G031082F01LogH1 q11EdgeS002G031082F01LogH2_exact hBridge32
theorem q11EdgeS002G031082F01LogH0_exact : hsum (q11EdgeS002G031082F01LogY ^ 2) 0 6 = q11EdgeS002G031082F01LogH0 := by
  have hBridge1 : q11EdgeS002G031082F01LogY = N3.frac (-58235467123) (2140787788429) := rfl
  have hInt2 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58235467123 : Int) * (-58235467123 : Int) * (4582972355086728866288041 : Int) = (3391369631034013897129 : Int) * 2140787788429 * 2140787788429 := rfl
  have hBridge6 : (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) = N3.frac (3391369631034013897129) (4582972355086728866288041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F01LogY ^ 2) = (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) := pow_two q11EdgeS002G031082F01LogY
  have hBridge8 : (q11EdgeS002G031082F01LogY ^ 2) = N3.frac (3391369631034013897129) (4582972355086728866288041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F01LogH0 = N3.frac (7007233443200664306205371523162394320500429578056281523269920873176860298454405000118802588656028573674050691515055743820623308) (7005504666322167331672123679638561609187832765315066529264945241078887073327029954690967135918043114177465443205869135577336465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F01LogH1 = N3.frac (509757728168922111315914258006634346194152941615472027607547650812647426692822922495461978858855244867) (1528594135757031878335074196590286750011212542479258702054894379431788228242660522301453049664888541865) := rfl
  have hInt19 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1528594135757031878335074196590286750011212542479258702054894379431788228242660522301453049664888541865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7005504666322167331672123679638561609187832765315066529264945241078887073327029954690967135918043114177465443205869135577336465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3391369631034013897129 : Int) * (509757728168922111315914258006634346194152941615472027607547650812647426692822922495461978858855244867 : Int) * (7005504666322167331672123679638561609187832765315066529264945241078887073327029954690967135918043114177465443205869135577336465 : Int) = (1728776878496974533247843523832711312596812741214994004975632097973225127375045427835452737985459496585248309186608243286843 : Int) * 4582972355086728866288041 * 1528594135757031878335074196590286750011212542479258702054894379431788228242660522301453049664888541865 := rfl
  have hBridge23 : ((q11EdgeS002G031082F01LogY ^ 2) * q11EdgeS002G031082F01LogH1) = N3.frac (1728776878496974533247843523832711312596812741214994004975632097973225127375045427835452737985459496585248309186608243286843) (7005504666322167331672123679638561609187832765315066529264945241078887073327029954690967135918043114177465443205869135577336465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7005504666322167331672123679638561609187832765315066529264945241078887073327029954690967135918043114177465443205869135577336465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7005504666322167331672123679638561609187832765315066529264945241078887073327029954690967135918043114177465443205869135577336465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7005504666322167331672123679638561609187832765315066529264945241078887073327029954690967135918043114177465443205869135577336465 + (1728776878496974533247843523832711312596812741214994004975632097973225127375045427835452737985459496585248309186608243286843 : Int) * 1) * (7005504666322167331672123679638561609187832765315066529264945241078887073327029954690967135918043114177465443205869135577336465 : Int) = (7007233443200664306205371523162394320500429578056281523269920873176860298454405000118802588656028573674050691515055743820623308 : Int) * 1 * 7005504666322167331672123679638561609187832765315066529264945241078887073327029954690967135918043114177465443205869135577336465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082F01LogY ^ 2) * q11EdgeS002G031082F01LogH1)) = N3.frac (7007233443200664306205371523162394320500429578056281523269920873176860298454405000118802588656028573674050691515055743820623308) (7005504666322167331672123679638561609187832765315066529264945241078887073327029954690967135918043114177465443205869135577336465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7005504666322167331672123679638561609187832765315066529264945241078887073327029954690967135918043114177465443205869135577336465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7005504666322167331672123679638561609187832765315066529264945241078887073327029954690967135918043114177465443205869135577336465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7007233443200664306205371523162394320500429578056281523269920873176860298454405000118802588656028573674050691515055743820623308 : Int) * 7005504666322167331672123679638561609187832765315066529264945241078887073327029954690967135918043114177465443205869135577336465 = (7007233443200664306205371523162394320500429578056281523269920873176860298454405000118802588656028573674050691515055743820623308 : Int) * 7005504666322167331672123679638561609187832765315066529264945241078887073327029954690967135918043114177465443205869135577336465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082F01LogY ^ 2) * q11EdgeS002G031082F01LogH1)) = q11EdgeS002G031082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F01LogY ^ 2) 0 5 q11EdgeS002G031082F01LogH1 q11EdgeS002G031082F01LogH0 q11EdgeS002G031082F01LogH1_exact hBridge32
theorem q11EdgeS002G031082F01LogP0_exact : (q11EdgeS002G031082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G031082F01LogP0 := by
  have hBridge1 : q11EdgeS002G031082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G031082F01LogP1_exact : (q11EdgeS002G031082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G031082F01LogP1 := by
  have hBridge1 : q11EdgeS002G031082F01LogP1 = N3.frac (3391369631034013897129) (4582972355086728866288041) := rfl
  have hBridge2 : q11EdgeS002G031082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082F01LogY = N3.frac (-58235467123) (2140787788429) := rfl
  have hInt4 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58235467123 : Int) * (-58235467123 : Int) * (4582972355086728866288041 : Int) = (3391369631034013897129 : Int) * 2140787788429 * 2140787788429 := rfl
  have hBridge8 : (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) = N3.frac (3391369631034013897129) (4582972355086728866288041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F01LogY ^ 2) = (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) := pow_two q11EdgeS002G031082F01LogY
  have hBridge10 : (q11EdgeS002G031082F01LogY ^ 2) = N3.frac (3391369631034013897129) (4582972355086728866288041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3391369631034013897129 : Int) * (4582972355086728866288041 : Int) = (3391369631034013897129 : Int) * 1 * 4582972355086728866288041 := rfl
  have hBridge15 : (q11EdgeS002G031082F01LogP0 * (q11EdgeS002G031082F01LogY ^ 2)) = N3.frac (3391369631034013897129) (4582972355086728866288041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3391369631034013897129 : Int) * 4582972355086728866288041 = (3391369631034013897129 : Int) * 4582972355086728866288041 := rfl
  have hBridge19 : (q11EdgeS002G031082F01LogP0 * (q11EdgeS002G031082F01LogY ^ 2)) = q11EdgeS002G031082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F01LogY ^ 2) 0 q11EdgeS002G031082F01LogP0 q11EdgeS002G031082F01LogP1 q11EdgeS002G031082F01LogP0_exact hBridge19
theorem q11EdgeS002G031082F01LogP2_exact : (q11EdgeS002G031082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G031082F01LogP2 := by
  have hBridge1 : q11EdgeS002G031082F01LogP2 = N3.frac (11501387974299783556511654323995902194442641) (21003635607489198018164688636460718894665979617681) := rfl
  have hBridge2 : q11EdgeS002G031082F01LogP1 = N3.frac (3391369631034013897129) (4582972355086728866288041) := rfl
  have hBridge3 : q11EdgeS002G031082F01LogY = N3.frac (-58235467123) (2140787788429) := rfl
  have hInt4 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58235467123 : Int) * (-58235467123 : Int) * (4582972355086728866288041 : Int) = (3391369631034013897129 : Int) * 2140787788429 * 2140787788429 := rfl
  have hBridge8 : (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) = N3.frac (3391369631034013897129) (4582972355086728866288041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F01LogY ^ 2) = (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) := pow_two q11EdgeS002G031082F01LogY
  have hBridge10 : (q11EdgeS002G031082F01LogY ^ 2) = N3.frac (3391369631034013897129) (4582972355086728866288041) := hBridge9.trans hBridge8
  have hInt11 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21003635607489198018164688636460718894665979617681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3391369631034013897129 : Int) * (3391369631034013897129 : Int) * (21003635607489198018164688636460718894665979617681 : Int) = (11501387974299783556511654323995902194442641 : Int) * 4582972355086728866288041 * 4582972355086728866288041 := rfl
  have hBridge15 : (q11EdgeS002G031082F01LogP1 * (q11EdgeS002G031082F01LogY ^ 2)) = N3.frac (11501387974299783556511654323995902194442641) (21003635607489198018164688636460718894665979617681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21003635607489198018164688636460718894665979617681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21003635607489198018164688636460718894665979617681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11501387974299783556511654323995902194442641 : Int) * 21003635607489198018164688636460718894665979617681 = (11501387974299783556511654323995902194442641 : Int) * 21003635607489198018164688636460718894665979617681 := rfl
  have hBridge19 : (q11EdgeS002G031082F01LogP1 * (q11EdgeS002G031082F01LogY ^ 2)) = q11EdgeS002G031082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F01LogY ^ 2) 1 q11EdgeS002G031082F01LogP1 q11EdgeS002G031082F01LogP2 q11EdgeS002G031082F01LogP1_exact hBridge19
theorem q11EdgeS002G031082F01LogP3_exact : (q11EdgeS002G031082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G031082F01LogP3 := by
  have hBridge1 : q11EdgeS002G031082F01LogP3 = N3.frac (39005457890780101470825347305667690438945034312294788346465077689) (96259081345438246982534223313463786670713841029639428000914070114802452921) := rfl
  have hBridge2 : q11EdgeS002G031082F01LogP2 = N3.frac (11501387974299783556511654323995902194442641) (21003635607489198018164688636460718894665979617681) := rfl
  have hBridge3 : q11EdgeS002G031082F01LogY = N3.frac (-58235467123) (2140787788429) := rfl
  have hInt4 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58235467123 : Int) * (-58235467123 : Int) * (4582972355086728866288041 : Int) = (3391369631034013897129 : Int) * 2140787788429 * 2140787788429 := rfl
  have hBridge8 : (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) = N3.frac (3391369631034013897129) (4582972355086728866288041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F01LogY ^ 2) = (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) := pow_two q11EdgeS002G031082F01LogY
  have hBridge10 : (q11EdgeS002G031082F01LogY ^ 2) = N3.frac (3391369631034013897129) (4582972355086728866288041) := hBridge9.trans hBridge8
  have hInt11 : (21003635607489198018164688636460718894665979617681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96259081345438246982534223313463786670713841029639428000914070114802452921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11501387974299783556511654323995902194442641 : Int) * (3391369631034013897129 : Int) * (96259081345438246982534223313463786670713841029639428000914070114802452921 : Int) = (39005457890780101470825347305667690438945034312294788346465077689 : Int) * 21003635607489198018164688636460718894665979617681 * 4582972355086728866288041 := rfl
  have hBridge15 : (q11EdgeS002G031082F01LogP2 * (q11EdgeS002G031082F01LogY ^ 2)) = N3.frac (39005457890780101470825347305667690438945034312294788346465077689) (96259081345438246982534223313463786670713841029639428000914070114802452921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96259081345438246982534223313463786670713841029639428000914070114802452921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96259081345438246982534223313463786670713841029639428000914070114802452921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39005457890780101470825347305667690438945034312294788346465077689 : Int) * 96259081345438246982534223313463786670713841029639428000914070114802452921 = (39005457890780101470825347305667690438945034312294788346465077689 : Int) * 96259081345438246982534223313463786670713841029639428000914070114802452921 := rfl
  have hBridge19 : (q11EdgeS002G031082F01LogP2 * (q11EdgeS002G031082F01LogY ^ 2)) = q11EdgeS002G031082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F01LogY ^ 2) 2 q11EdgeS002G031082F01LogP2 q11EdgeS002G031082F01LogP3 q11EdgeS002G031082F01LogP2_exact hBridge19
theorem q11EdgeS002G031082F01LogP4_exact : (q11EdgeS002G031082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G031082F01LogP4 := by
  have hBridge1 : q11EdgeS002G031082F01LogP4 = N3.frac (132281925335367678659422051046457914490527927186218808370158140867269753922304639054881) (441152708732188132275634688770645526698762638522152583565626083530097612768444595180794530927817761) := rfl
  have hBridge2 : q11EdgeS002G031082F01LogP3 = N3.frac (39005457890780101470825347305667690438945034312294788346465077689) (96259081345438246982534223313463786670713841029639428000914070114802452921) := rfl
  have hBridge3 : q11EdgeS002G031082F01LogY = N3.frac (-58235467123) (2140787788429) := rfl
  have hInt4 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58235467123 : Int) * (-58235467123 : Int) * (4582972355086728866288041 : Int) = (3391369631034013897129 : Int) * 2140787788429 * 2140787788429 := rfl
  have hBridge8 : (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) = N3.frac (3391369631034013897129) (4582972355086728866288041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F01LogY ^ 2) = (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) := pow_two q11EdgeS002G031082F01LogY
  have hBridge10 : (q11EdgeS002G031082F01LogY ^ 2) = N3.frac (3391369631034013897129) (4582972355086728866288041) := hBridge9.trans hBridge8
  have hInt11 : (96259081345438246982534223313463786670713841029639428000914070114802452921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (441152708732188132275634688770645526698762638522152583565626083530097612768444595180794530927817761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39005457890780101470825347305667690438945034312294788346465077689 : Int) * (3391369631034013897129 : Int) * (441152708732188132275634688770645526698762638522152583565626083530097612768444595180794530927817761 : Int) = (132281925335367678659422051046457914490527927186218808370158140867269753922304639054881 : Int) * 96259081345438246982534223313463786670713841029639428000914070114802452921 * 4582972355086728866288041 := rfl
  have hBridge15 : (q11EdgeS002G031082F01LogP3 * (q11EdgeS002G031082F01LogY ^ 2)) = N3.frac (132281925335367678659422051046457914490527927186218808370158140867269753922304639054881) (441152708732188132275634688770645526698762638522152583565626083530097612768444595180794530927817761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (441152708732188132275634688770645526698762638522152583565626083530097612768444595180794530927817761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (441152708732188132275634688770645526698762638522152583565626083530097612768444595180794530927817761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132281925335367678659422051046457914490527927186218808370158140867269753922304639054881 : Int) * 441152708732188132275634688770645526698762638522152583565626083530097612768444595180794530927817761 = (132281925335367678659422051046457914490527927186218808370158140867269753922304639054881 : Int) * 441152708732188132275634688770645526698762638522152583565626083530097612768444595180794530927817761 := rfl
  have hBridge19 : (q11EdgeS002G031082F01LogP3 * (q11EdgeS002G031082F01LogY ^ 2)) = q11EdgeS002G031082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F01LogY ^ 2) 3 q11EdgeS002G031082F01LogP3 q11EdgeS002G031082F01LogP4 q11EdgeS002G031082F01LogP3_exact hBridge19
theorem q11EdgeS002G031082F01LogP5_exact : (q11EdgeS002G031082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G031082F01LogP5 := by
  have hBridge1 : q11EdgeS002G031082F01LogP5 = N3.frac (448616904317074859424913990978002251593659655720030443787776574579066168493868290674146379970323198119336649) (2021790668491245983166558060501749382160990697060625260971124167699534508896689741613554728980676223427839954749168581696201) := rfl
  have hBridge2 : q11EdgeS002G031082F01LogP4 = N3.frac (132281925335367678659422051046457914490527927186218808370158140867269753922304639054881) (441152708732188132275634688770645526698762638522152583565626083530097612768444595180794530927817761) := rfl
  have hBridge3 : q11EdgeS002G031082F01LogY = N3.frac (-58235467123) (2140787788429) := rfl
  have hInt4 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58235467123 : Int) * (-58235467123 : Int) * (4582972355086728866288041 : Int) = (3391369631034013897129 : Int) * 2140787788429 * 2140787788429 := rfl
  have hBridge8 : (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) = N3.frac (3391369631034013897129) (4582972355086728866288041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F01LogY ^ 2) = (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) := pow_two q11EdgeS002G031082F01LogY
  have hBridge10 : (q11EdgeS002G031082F01LogY ^ 2) = N3.frac (3391369631034013897129) (4582972355086728866288041) := hBridge9.trans hBridge8
  have hInt11 : (441152708732188132275634688770645526698762638522152583565626083530097612768444595180794530927817761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2021790668491245983166558060501749382160990697060625260971124167699534508896689741613554728980676223427839954749168581696201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132281925335367678659422051046457914490527927186218808370158140867269753922304639054881 : Int) * (3391369631034013897129 : Int) * (2021790668491245983166558060501749382160990697060625260971124167699534508896689741613554728980676223427839954749168581696201 : Int) = (448616904317074859424913990978002251593659655720030443787776574579066168493868290674146379970323198119336649 : Int) * 441152708732188132275634688770645526698762638522152583565626083530097612768444595180794530927817761 * 4582972355086728866288041 := rfl
  have hBridge15 : (q11EdgeS002G031082F01LogP4 * (q11EdgeS002G031082F01LogY ^ 2)) = N3.frac (448616904317074859424913990978002251593659655720030443787776574579066168493868290674146379970323198119336649) (2021790668491245983166558060501749382160990697060625260971124167699534508896689741613554728980676223427839954749168581696201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2021790668491245983166558060501749382160990697060625260971124167699534508896689741613554728980676223427839954749168581696201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2021790668491245983166558060501749382160990697060625260971124167699534508896689741613554728980676223427839954749168581696201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (448616904317074859424913990978002251593659655720030443787776574579066168493868290674146379970323198119336649 : Int) * 2021790668491245983166558060501749382160990697060625260971124167699534508896689741613554728980676223427839954749168581696201 = (448616904317074859424913990978002251593659655720030443787776574579066168493868290674146379970323198119336649 : Int) * 2021790668491245983166558060501749382160990697060625260971124167699534508896689741613554728980676223427839954749168581696201 := rfl
  have hBridge19 : (q11EdgeS002G031082F01LogP4 * (q11EdgeS002G031082F01LogY ^ 2)) = q11EdgeS002G031082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F01LogY ^ 2) 4 q11EdgeS002G031082F01LogP4 q11EdgeS002G031082F01LogP5 q11EdgeS002G031082F01LogP4_exact hBridge19
theorem q11EdgeS002G031082F01LogP6_exact : (q11EdgeS002G031082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G031082F01LogP6 := by
  have hBridge1 : q11EdgeS002G031082F01LogP6 = N3.frac (1521425745269419682241018854056475985693157311246463801295616755980397261685002283838215166786206260384912944617619922044805580721) (9265810741467697512907117252771912501529905189277033076424973997346369819247188669899832848119044482913135152441272721325513345462600136678421432241) := rfl
  have hBridge2 : q11EdgeS002G031082F01LogP5 = N3.frac (448616904317074859424913990978002251593659655720030443787776574579066168493868290674146379970323198119336649) (2021790668491245983166558060501749382160990697060625260971124167699534508896689741613554728980676223427839954749168581696201) := rfl
  have hBridge3 : q11EdgeS002G031082F01LogY = N3.frac (-58235467123) (2140787788429) := rfl
  have hInt4 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58235467123 : Int) * (-58235467123 : Int) * (4582972355086728866288041 : Int) = (3391369631034013897129 : Int) * 2140787788429 * 2140787788429 := rfl
  have hBridge8 : (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) = N3.frac (3391369631034013897129) (4582972355086728866288041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F01LogY ^ 2) = (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) := pow_two q11EdgeS002G031082F01LogY
  have hBridge10 : (q11EdgeS002G031082F01LogY ^ 2) = N3.frac (3391369631034013897129) (4582972355086728866288041) := hBridge9.trans hBridge8
  have hInt11 : (2021790668491245983166558060501749382160990697060625260971124167699534508896689741613554728980676223427839954749168581696201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9265810741467697512907117252771912501529905189277033076424973997346369819247188669899832848119044482913135152441272721325513345462600136678421432241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (448616904317074859424913990978002251593659655720030443787776574579066168493868290674146379970323198119336649 : Int) * (3391369631034013897129 : Int) * (9265810741467697512907117252771912501529905189277033076424973997346369819247188669899832848119044482913135152441272721325513345462600136678421432241 : Int) = (1521425745269419682241018854056475985693157311246463801295616755980397261685002283838215166786206260384912944617619922044805580721 : Int) * 2021790668491245983166558060501749382160990697060625260971124167699534508896689741613554728980676223427839954749168581696201 * 4582972355086728866288041 := rfl
  have hBridge15 : (q11EdgeS002G031082F01LogP5 * (q11EdgeS002G031082F01LogY ^ 2)) = N3.frac (1521425745269419682241018854056475985693157311246463801295616755980397261685002283838215166786206260384912944617619922044805580721) (9265810741467697512907117252771912501529905189277033076424973997346369819247188669899832848119044482913135152441272721325513345462600136678421432241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9265810741467697512907117252771912501529905189277033076424973997346369819247188669899832848119044482913135152441272721325513345462600136678421432241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9265810741467697512907117252771912501529905189277033076424973997346369819247188669899832848119044482913135152441272721325513345462600136678421432241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1521425745269419682241018854056475985693157311246463801295616755980397261685002283838215166786206260384912944617619922044805580721 : Int) * 9265810741467697512907117252771912501529905189277033076424973997346369819247188669899832848119044482913135152441272721325513345462600136678421432241 = (1521425745269419682241018854056475985693157311246463801295616755980397261685002283838215166786206260384912944617619922044805580721 : Int) * 9265810741467697512907117252771912501529905189277033076424973997346369819247188669899832848119044482913135152441272721325513345462600136678421432241 := rfl
  have hBridge19 : (q11EdgeS002G031082F01LogP5 * (q11EdgeS002G031082F01LogY ^ 2)) = q11EdgeS002G031082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F01LogY ^ 2) 5 q11EdgeS002G031082F01LogP5 q11EdgeS002G031082F01LogP6 q11EdgeS002G031082F01LogP5_exact hBridge19
def q11EdgeS002G031082F01LogPositive : QI := ⟨((1494329570547 : Rat) / 549755813888), ((373582392637 : Rat) / 137438953472)⟩
theorem q11EdgeS002G031082F01LogPositive_exact : logPos q11EdgeS002G031082F01LogArgument q11EdgeS002G031082F01LogK = q11EdgeS002G031082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G031082F01LogArgument q11EdgeS002G031082F01LogK q11EdgeS002G031082F01LogDown q11EdgeS002G031082F01LogUp q11EdgeS002G031082F01LogY q11EdgeS002G031082F01LogH0 q11EdgeS002G031082F01LogP6 q11EdgeS002G031082F01LogPositive
    q11EdgeS002G031082F01LogDown_exact q11EdgeS002G031082F01LogUp_exact q11EdgeS002G031082F01LogY_exact q11EdgeS002G031082F01LogH0_exact q11EdgeS002G031082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F01LogDown = N3.frac (1041276160653) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G031082F01LogUp = N3.frac (520638080327) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G031082F01LogY = N3.frac (-58235467123) (2140787788429) := rfl
  have hBridge7 : q11EdgeS002G031082F01LogH0 = N3.frac (7007233443200664306205371523162394320500429578056281523269920873176860298454405000118802588656028573674050691515055743820623308) (7005504666322167331672123679638561609187832765315066529264945241078887073327029954690967135918043114177465443205869135577336465) := rfl
  have hBridge8 : q11EdgeS002G031082F01LogP6 = N3.frac (1521425745269419682241018854056475985693157311246463801295616755980397261685002283838215166786206260384912944617619922044805580721) (9265810741467697512907117252771912501529905189277033076424973997346369819247188669899832848119044482913135152441272721325513345462600136678421432241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1041276160653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1041276160652 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G031082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2140787788429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2140787788428 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-58235467123 : Int) * 1 < (0 : Int) * 2140787788429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58235467122 rfl
  have hBridge16 : q11EdgeS002G031082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G031082F01LogY) = N3.frac (58235467123) (2140787788429) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-58235467123) (2140787788429))
  have hInt18 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7005504666322167331672123679638561609187832765315066529264945241078887073327029954690967135918043114177465443205869135577336465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14997298841444872199188437778683198005399883912514344654578102929645058899632408811769911609045107768997448181589264890505396093001766763485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-58235467123 : Int) * (7007233443200664306205371523162394320500429578056281523269920873176860298454405000118802588656028573674050691515055743820623308 : Int) * (14997298841444872199188437778683198005399883912514344654578102929645058899632408811769911609045107768997448181589264890505396093001766763485 : Int) = (-408069512804698374095782518223124047441464691600273344892017836464702500475005470098945339245805444757943762363960443828778219062401502884 : Int) * 2140787788429 * 7005504666322167331672123679638561609187832765315066529264945241078887073327029954690967135918043114177465443205869135577336465 := rfl
  have hBridge22 : (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogH0) = N3.frac (-408069512804698374095782518223124047441464691600273344892017836464702500475005470098945339245805444757943762363960443828778219062401502884) (14997298841444872199188437778683198005399883912514344654578102929645058899632408811769911609045107768997448181589264890505396093001766763485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14997298841444872199188437778683198005399883912514344654578102929645058899632408811769911609045107768997448181589264890505396093001766763485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14997298841444872199188437778683198005399883912514344654578102929645058899632408811769911609045107768997448181589264890505396093001766763485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-408069512804698374095782518223124047441464691600273344892017836464702500475005470098945339245805444757943762363960443828778219062401502884 : Int) * (14997298841444872199188437778683198005399883912514344654578102929645058899632408811769911609045107768997448181589264890505396093001766763485 : Int) = (-816139025609396748191565036446248094882929383200546689784035672929405000950010940197890678491610889515887524727920887657556438124803005768 : Int) * 1 * 14997298841444872199188437778683198005399883912514344654578102929645058899632408811769911609045107768997448181589264890505396093001766763485 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogH0)) = N3.frac (-816139025609396748191565036446248094882929383200546689784035672929405000950010940197890678491610889515887524727920887657556438124803005768) (14997298841444872199188437778683198005399883912514344654578102929645058899632408811769911609045107768997448181589264890505396093001766763485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9265810741467697512907117252771912501529905189277033076424973997346369819247188669899832848119044482913135152441272721325513345462600136678421432241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19836134485228304840199171226055372734118902809158430285082502221522966760037741510310569283881537491092284482309530009388492140246004808531750943894045067339389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58235467123 : Int) * (1521425745269419682241018854056475985693157311246463801295616755980397261685002283838215166786206260384912944617619922044805580721 : Int) * (19836134485228304840199171226055372734118902809158430285082502221522966760037741510310569283881537491092284482309530009388492140246004808531750943894045067339389 : Int) = (88600938968723062682435960437429042450072880965160520850360494396904338365336178082640293596378076246542375111496524776750098329004718135683 : Int) * 2140787788429 * 9265810741467697512907117252771912501529905189277033076424973997346369819247188669899832848119044482913135152441272721325513345462600136678421432241 := rfl
  have hBridge32 : ((-q11EdgeS002G031082F01LogY) * q11EdgeS002G031082F01LogP6) = N3.frac (88600938968723062682435960437429042450072880965160520850360494396904338365336178082640293596378076246542375111496524776750098329004718135683) (19836134485228304840199171226055372734118902809158430285082502221522966760037741510310569283881537491092284482309530009388492140246004808531750943894045067339389) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2140787788429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-58235467123 : Int) * (-58235467123 : Int) * (4582972355086728866288041 : Int) = (3391369631034013897129 : Int) * 2140787788429 * 2140787788429 := rfl
  have hBridge37 : (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) = N3.frac (3391369631034013897129) (4582972355086728866288041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G031082F01LogY ^ 2) = (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogY) := pow_two q11EdgeS002G031082F01LogY
  have hBridge39 : (q11EdgeS002G031082F01LogY ^ 2) = N3.frac (3391369631034013897129) (4582972355086728866288041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4582972355086728866288041 - (3391369631034013897129 : Int) * 1) * (4582972355086728866288041 : Int) = (4579580985455694852390912 : Int) * 1 * 4582972355086728866288041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G031082F01LogY ^ 2)) = N3.frac (4579580985455694852390912) (4582972355086728866288041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19836134485228304840199171226055372734118902809158430285082502221522966760037741510310569283881537491092284482309530009388492140246004808531750943894045067339389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4582972355086728866288041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19821455875173927425966268014657489027219808065182135041517909965145475258452354916121389336903266801829719520623782995199982291495889765119758173523036862414848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4579580985455694852390912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (88600938968723062682435960437429042450072880965160520850360494396904338365336178082640293596378076246542375111496524776750098329004718135683 : Int) * 4582972355086728866288041 * (19821455875173927425966268014657489027219808065182135041517909965145475258452354916121389336903266801829719520623782995199982291495889765119758173523036862414848 : Int) = (88600938968723062682435960437429042450072880965160520850360494396904338365336178082640293596378076246542375111496524776750098329004718135683 : Int) * 19836134485228304840199171226055372734118902809158430285082502221522966760037741510310569283881537491092284482309530009388492140246004808531750943894045067339389 * (4579580985455694852390912 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G031082F01LogY) * q11EdgeS002G031082F01LogP6) / ((1 : Rat) - (q11EdgeS002G031082F01LogY ^ 2))) = N3.frac (88600938968723062682435960437429042450072880965160520850360494396904338365336178082640293596378076246542375111496524776750098329004718135683) (19821455875173927425966268014657489027219808065182135041517909965145475258452354916121389336903266801829719520623782995199982291495889765119758173523036862414848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19821455875173927425966268014657489027219808065182135041517909965145475258452354916121389336903266801829719520623782995199982291495889765119758173523036862414848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9910727937586963712983134007328744513609904032591067520758954982572737629226177458060694668451633400914859760311891497599991145747944882559879086761518431207424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (88600938968723062682435960437429042450072880965160520850360494396904338365336178082640293596378076246542375111496524776750098329004718135683 : Int) * (9910727937586963712983134007328744513609904032591067520758954982572737629226177458060694668451633400914859760311891497599991145747944882559879086761518431207424 : Int) = (88600938968723062682435960437429042450072880965160520850360494396904338365336178082640293596378076246542375111496524776750098329004718135683 : Int) * 1 * 19821455875173927425966268014657489027219808065182135041517909965145475258452354916121389336903266801829719520623782995199982291495889765119758173523036862414848 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G031082F01LogY) * q11EdgeS002G031082F01LogP6) / ((1 : Rat) - (q11EdgeS002G031082F01LogY ^ 2)))) = N3.frac (88600938968723062682435960437429042450072880965160520850360494396904338365336178082640293596378076246542375111496524776750098329004718135683) (9910727937586963712983134007328744513609904032591067520758954982572737629226177458060694668451633400914859760311891497599991145747944882559879086761518431207424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G031082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G031082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G031082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G031082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((520638080327 : Int) * 1099511627776 - (1041276160653 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G031082F01LogUp - q11EdgeS002G031082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1041276160653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1041276160653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1041276160653 : Int) = (1 : Int) * 1099511627776 * (1041276160653 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G031082F01LogUp - q11EdgeS002G031082F01LogDown) / q11EdgeS002G031082F01LogDown) = N3.frac (1) (1041276160653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14997298841444872199188437778683198005399883912514344654578102929645058899632408811769911609045107768997448181589264890505396093001766763485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9910727937586963712983134007328744513609904032591067520758954982572737629226177458060694668451633400914859760311891497599991145747944882559879086761518431207424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (11446890767912943088495519778464699913219439157642682986476593004871511961756234964060102342061636578056663023160234679727989773338876339356660345209553788044574720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-816139025609396748191565036446248094882929383200546689784035672929405000950010940197890678491610889515887524727920887657556438124803005768 : Int) * 9910727937586963712983134007328744513609904032591067520758954982572737629226177458060694668451633400914859760311891497599991145747944882559879086761518431207424 - (88600938968723062682435960437429042450072880965160520850360494396904338365336178082640293596378076246542375111496524776750098329004718135683 : Int) * 14997298841444872199188437778683198005399883912514344654578102929645058899632408811769911609045107768997448181589264890505396093001766763485) * (11446890767912943088495519778464699913219439157642682986476593004871511961756234964060102342061636578056663023160234679727989773338876339356660345209553788044574720 : Int) = (-622929127194855289793077614184796262144738185552436587364928115093943825790452972462489002620656457643440607785941196226896031393101272762962711413808265934510601 : Int) * 14997298841444872199188437778683198005399883912514344654578102929645058899632408811769911609045107768997448181589264890505396093001766763485 * 9910727937586963712983134007328744513609904032591067520758954982572737629226177458060694668451633400914859760311891497599991145747944882559879086761518431207424 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082F01LogY) * q11EdgeS002G031082F01LogP6) / ((1 : Rat) - (q11EdgeS002G031082F01LogY ^ 2))))) = N3.frac (-622929127194855289793077614184796262144738185552436587364928115093943825790452972462489002620656457643440607785941196226896031393101272762962711413808265934510601) (11446890767912943088495519778464699913219439157642682986476593004871511961756234964060102342061636578056663023160234679727989773338876339356660345209553788044574720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G031082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11446890767912943088495519778464699913219439157642682986476593004871511961756234964060102342061636578056663023160234679727989773338876339356660345209553788044574720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1091660572806639012193252542349309912988609233631389902732524204718733974624274727254877313810504586988130857769034831974791505178344377456346544762568835072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-622929127194855289793077614184796262144738185552436587364928115093943825790452972462489002620656457643440607785941196226896031393101272762962711413808265934510601 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 11446890767912943088495519778464699913219439157642682986476593004871511961756234964060102342061636578056663023160234679727989773338876339356660345209553788044574720) * (1091660572806639012193252542349309912988609233631389902732524204718733974624274727254877313810504586988130857769034831974791505178344377456346544762568835072000000000000000000000 : Int) = (2967318641722797377679635706534411561671743054593354767080091290950624969070718926770878103613221186204664295254764292296179014404689457638053994629875992765779365832677241126471 : Int) * 11446890767912943088495519778464699913219439157642682986476593004871511961756234964060102342061636578056663023160234679727989773338876339356660345209553788044574720 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082F01LogY) * q11EdgeS002G031082F01LogP6) / ((1 : Rat) - (q11EdgeS002G031082F01LogY ^ 2))))) + ((q11EdgeS002G031082F01LogK : Rat) * L2.lo)) = N3.frac (2967318641722797377679635706534411561671743054593354767080091290950624969070718926770878103613221186204664295254764292296179014404689457638053994629875992765779365832677241126471) (1091660572806639012193252542349309912988609233631389902732524204718733974624274727254877313810504586988130857769034831974791505178344377456346544762568835072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14997298841444872199188437778683198005399883912514344654578102929645058899632408811769911609045107768997448181589264890505396093001766763485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9910727937586963712983134007328744513609904032591067520758954982572737629226177458060694668451633400914859760311891497599991145747944882559879086761518431207424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11446890767912943088495519778464699913219439157642682986476593004871511961756234964060102342061636578056663023160234679727989773338876339356660345209553788044574720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-816139025609396748191565036446248094882929383200546689784035672929405000950010940197890678491610889515887524727920887657556438124803005768 : Int) * 9910727937586963712983134007328744513609904032591067520758954982572737629226177458060694668451633400914859760311891497599991145747944882559879086761518431207424 + (88600938968723062682435960437429042450072880965160520850360494396904338365336178082640293596378076246542375111496524776750098329004718135683 : Int) * 14997298841444872199188437778683198005399883912514344654578102929645058899632408811769911609045107768997448181589264890505396093001766763485) * (11446890767912943088495519778464699913219439157642682986476593004871511961756234964060102342061636578056663023160234679727989773338876339356660345209553788044574720 : Int) = (-622929127194855289588409445167045987348311116941975499305259760064423022626120230405639980996729886272541529578307840097383144885544300528669984273807367041082871 : Int) * 14997298841444872199188437778683198005399883912514344654578102929645058899632408811769911609045107768997448181589264890505396093001766763485 * 9910727937586963712983134007328744513609904032591067520758954982572737629226177458060694668451633400914859760311891497599991145747944882559879086761518431207424 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082F01LogY) * q11EdgeS002G031082F01LogP6) / ((1 : Rat) - (q11EdgeS002G031082F01LogY ^ 2))))) = N3.frac (-622929127194855289588409445167045987348311116941975499305259760064423022626120230405639980996729886272541529578307840097383144885544300528669984273807367041082871) (11446890767912943088495519778464699913219439157642682986476593004871511961756234964060102342061636578056663023160234679727989773338876339356660345209553788044574720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11446890767912943088495519778464699913219439157642682986476593004871511961756234964060102342061636578056663023160234679727989773338876339356660345209553788044574720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1041276160653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (11446890767912943088495519778464699913219439157642682986476593004871511961756234964060102342061636578056663023160234679727989773338876339356660345209553788044574720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-622929127194855289588409445167045987348311116941975499305259760064423022626120230405639980996729886272541529578307840097383144885544300528669984273807367041082871 : Int) * 1041276160653 + (1 : Int) * 11446890767912943088495519778464699913219439157642682986476593004871511961756234964060102342061636578056663023160234679727989773338876339356660345209553788044574720) * (11446890767912943088495519778464699913219439157642682986476593004871511961756234964060102342061636578056663023160234679727989773338876339356660345209553788044574720 : Int) = (-622929127183862153280809331591380675262845479160149804106293038285686319690986821661206497516281205271980979066241354738896862302606410884984648769698508675376631 : Int) * 11446890767912943088495519778464699913219439157642682986476593004871511961756234964060102342061636578056663023160234679727989773338876339356660345209553788044574720 * 1041276160653 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082F01LogY) * q11EdgeS002G031082F01LogP6) / ((1 : Rat) - (q11EdgeS002G031082F01LogY ^ 2))))) + ((q11EdgeS002G031082F01LogUp - q11EdgeS002G031082F01LogDown) / q11EdgeS002G031082F01LogDown)) = N3.frac (-622929127183862153280809331591380675262845479160149804106293038285686319690986821661206497516281205271980979066241354738896862302606410884984648769698508675376631) (11446890767912943088495519778464699913219439157642682986476593004871511961756234964060102342061636578056663023160234679727989773338876339356660345209553788044574720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G031082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11446890767912943088495519778464699913219439157642682986476593004871511961756234964060102342061636578056663023160234679727989773338876339356660345209553788044574720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1091660572806639012193252542349309912988609233631389902732524204718733974624274727254877313810504586988130857769034831974791505178344377456346544762568835072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-622929127183862153280809331591380675262845479160149804106293038285686319690986821661206497516281205271980979066241354738896862302606410884984648769698508675376631 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 11446890767912943088495519778464699913219439157642682986476593004871511961756234964060102342061636578056663023160234679727989773338876339356660345209553788044574720) * (1091660572806639012193252542349309912988609233631389902732524204718733974624274727254877313810504586988130857769034831974791505178344377456346544762568835072000000000000000000000 : Int) = (2967318641723845764878852152997526048293206332935234190499234284251904822705111905708100446385838544624816963071684228266506946875310166160554034849894881488824773259591285998009 : Int) * 11446890767912943088495519778464699913219439157642682986476593004871511961756234964060102342061636578056663023160234679727989773338876339356660345209553788044574720 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082F01LogY) * q11EdgeS002G031082F01LogP6) / ((1 : Rat) - (q11EdgeS002G031082F01LogY ^ 2))))) + ((q11EdgeS002G031082F01LogUp - q11EdgeS002G031082F01LogDown) / q11EdgeS002G031082F01LogDown)) + ((q11EdgeS002G031082F01LogK : Rat) * L2.hi)) = N3.frac (2967318641723845764878852152997526048293206332935234190499234284251904822705111905708100446385838544624816963071684228266506946875310166160554034849894881488824773259591285998009) (1091660572806639012193252542349309912988609233631389902732524204718733974624274727254877313810504586988130857769034831974791505178344377456346544762568835072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1091660572806639012193252542349309912988609233631389902732524204718733974624274727254877313810504586988130857769034831974791505178344377456346544762568835072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2988659141094 : Int) * 1091660572806639012193252542349309912988609233631389902732524204718733974624274727254877313810504586988130857769034831974791505178344377456346544762568835072000000000000000000000 ≤ (2967318641722797377679635706534411561671743054593354767080091290950624969070718926770878103613221186204664295254764292296179014404689457638053994629875992765779365832677241126471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 228490578361769178422270455855670948774608406870520582545975735794123512167181981400270335925657006712641682623457107153296757774542927160516659590407187191951042994981092458496 rfl
  have hInt115 : (2967318641722797377679635706534411561671743054593354767080091290950624969070718926770878103613221186204664295254764292296179014404689457638053994629875992765779365832677241126471 : Int) * 1099511627776 < ((2988659141094 : Int)+1) * 1091660572806639012193252542349309912988609233631389902732524204718733974624274727254877313810504586988130857769034831974791505178344377456346544762568835072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 863169994444869833770982086493638964214000826760869320186548468924610462457092745854606977884847580275489175145577724821494747403801450295829885172161647880048957005018907541503 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082F01LogY) * q11EdgeS002G031082F01LogP6) / ((1 : Rat) - (q11EdgeS002G031082F01LogY ^ 2))))) + ((q11EdgeS002G031082F01LogK : Rat) * L2.lo))) = N3.frac (2988659141094) 1099511627776 := root129_rdn_cert (2988659141094 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1091660572806639012193252542349309912988609233631389902732524204718733974624274727254877313810504586988130857769034831974791505178344377456346544762568835072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2988659141096 : Int)-1) * 1091660572806639012193252542349309912988609233631389902732524204718733974624274727254877313810504586988130857769034831974791505178344377456346544762568835072000000000000000000000 < (2967318641723845764878852152997526048293206332935234190499234284251904822705111905708100446385838544624816963071684228266506946875310166160554034849894881488824773259591285998009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289543921505126808638385041318024944475210247941378763408727384741843386473927872102133818650431933535157978255381342471285777264653693042607636170104316047332272136032285097983 rfl
  have hInt119 : (2967318641723845764878852152997526048293206332935234190499234284251904822705111905708100446385838544624816963071684228266506946875310166160554034849894881488824773259591285998009 : Int) * 1099511627776 ≤ (2988659141096 : Int) * 1091660572806639012193252542349309912988609233631389902732524204718733974624274727254877313810504586988130857769034831974791505178344377456346544762568835072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 802116651301512203554867501031284968513398985690011139323796819976890588150346855152743495160072653452972879513653489503505727913690684413738908592464519024667727863967714902016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082F01LogY) * q11EdgeS002G031082F01LogP6) / ((1 : Rat) - (q11EdgeS002G031082F01LogY ^ 2))))) + ((q11EdgeS002G031082F01LogUp - q11EdgeS002G031082F01LogDown) / q11EdgeS002G031082F01LogDown)) + ((q11EdgeS002G031082F01LogK : Rat) * L2.hi))) = N3.frac (2988659141096) 1099511627776 := root129_rup_cert (2988659141096 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G031082F01LogPositive.lo = N3.frac (1494329570547) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G031082F01LogPositive.hi = N3.frac (373582392637) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2988659141094 : Int) * 549755813888 = (1494329570547 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082F01LogY) * q11EdgeS002G031082F01LogP6) / ((1 : Rat) - (q11EdgeS002G031082F01LogY ^ 2))))) + ((q11EdgeS002G031082F01LogK : Rat) * L2.lo))) = q11EdgeS002G031082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2988659141096 : Int) * 137438953472 = (373582392637 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G031082F01LogY * q11EdgeS002G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082F01LogY) * q11EdgeS002G031082F01LogP6) / ((1 : Rat) - (q11EdgeS002G031082F01LogY ^ 2))))) + ((q11EdgeS002G031082F01LogUp - q11EdgeS002G031082F01LogDown) / q11EdgeS002G031082F01LogDown)) + ((q11EdgeS002G031082F01LogK : Rat) * L2.hi))) = q11EdgeS002G031082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G031082F01LogValue : QI := ⟨((1494329570547 : Rat) / 549755813888), ((373582392637 : Rat) / 137438953472)⟩
theorem q11EdgeS002G031082F01LogValue_exact : logI q11EdgeS002G031082F01LogArgument = q11EdgeS002G031082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G031082F01LogArgument q11EdgeS002G031082F01LogK q11EdgeS002G031082F01LogPositive q11EdgeS002G031082F01LogValue q11EdgeS002G031082F01LogK_exact q11EdgeS002G031082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F01LogArgument = N3.frac (984070703277302883194363282550443879161) (64944177496557835733102512254025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64944177496557835733102512254025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64944177496557835733102512254024999999 rfl
  have hInt7 : (0 : Int) * 64944177496557835733102512254025000000 < (984070703277302883194363282550443879161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 984070703277302883194363282550443879160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G031082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082F01LogPositive.lo = N3.frac (1494329570547) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G031082F01LogPositive.hi = N3.frac (373582392637) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G031082F01LogValue.lo = N3.frac (1494329570547) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G031082F01LogValue.hi = N3.frac (373582392637) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1494329570547 : Int) * 549755813888 = (1494329570547 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G031082F01LogPositive.lo = q11EdgeS002G031082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (373582392637 : Int) * 137438953472 = (373582392637 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G031082F01LogPositive.hi = q11EdgeS002G031082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G031082F01AtanMagnitude : Rat := ((31330561544977698869 : Rat) / 1570546578000000000)
def q11EdgeS002G031082F01AtanReduced : Rat := ((1570546578000000000 : Rat) / 31330561544977698869)
def q11EdgeS002G031082F01AtanRatio : Rat := ((1570546578000000000 : Rat) / 31330561544977698869)
def q11EdgeS002G031082F01AtanDown : Rat := ((3444787891 : Rat) / 68719476736)
def q11EdgeS002G031082F01AtanUp : Rat := ((55116606257 : Rat) / 1099511627776)
def q11EdgeS002G031082F01AtanIndex : Nat := 0
theorem q11EdgeS002G031082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G031082F01AtanArgument = q11EdgeS002G031082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G031082F01AtanArgument = N3.frac (31330561544977698869) (1570546578000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt5 : (0 : Int) * 1570546578000000000 ≤ (31330561544977698869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31330561544977698869 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G031082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G031082F01AtanMagnitude = N3.frac (31330561544977698869) (1570546578000000000) := rfl
  have hInt8 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31330561544977698869 : Int) * 1570546578000000000 = (31330561544977698869 : Int) * 1570546578000000000 := rfl
  have hBridge11 : q11EdgeS002G031082F01AtanArgument = q11EdgeS002G031082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G031082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G031082F01AtanMagnitude = q11EdgeS002G031082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G031082F01AtanMagnitude = N3.frac (31330561544977698869) (1570546578000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt5 : (1 : Int) * 1570546578000000000 < (31330561544977698869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29760014966977698868 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G031082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31330561544977698869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31330561544977698869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1570546578000000000 * (31330561544977698869 : Int) = (1570546578000000000 : Int) * 1 * (31330561544977698869 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G031082F01AtanMagnitude) = N3.frac (1570546578000000000) (31330561544977698869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G031082F01AtanReduced = N3.frac (1570546578000000000) (31330561544977698869) := rfl
  have hInt14 : (31330561544977698869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (31330561544977698869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1570546578000000000 : Int) * 31330561544977698869 = (1570546578000000000 : Int) * 31330561544977698869 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G031082F01AtanMagnitude) = q11EdgeS002G031082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G031082F01AtanIndex_exact : atIdx q11EdgeS002G031082F01AtanReduced = q11EdgeS002G031082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G031082F01AtanReduced = N3.frac (1570546578000000000) (31330561544977698869) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (31330561544977698869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31330561544977698868 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1570546578000000000 : Int) * 8 < (1 : Int) * 31330561544977698869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18766188920977698868 rfl
  have hBridge13 : q11EdgeS002G031082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G031082F01AtanIndex]
theorem q11EdgeS002G031082F01AtanRatio_exact : (q11EdgeS002G031082F01AtanReduced - (q11EdgeS002G031082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G031082F01AtanReduced * ((q11EdgeS002G031082F01AtanIndex : Rat) / 4)) = q11EdgeS002G031082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G031082F01AtanReduced = N3.frac (1570546578000000000) (31330561544977698869) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G031082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G031082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G031082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G031082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (31330561544977698869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31330561544977698869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1570546578000000000 : Int) * 1 - (0 : Int) * 31330561544977698869) * (31330561544977698869 : Int) = (1570546578000000000 : Int) * 31330561544977698869 * 1 := rfl
  have hBridge16 : (q11EdgeS002G031082F01AtanReduced - ((q11EdgeS002G031082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1570546578000000000) (31330561544977698869) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (31330561544977698869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1570546578000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 31330561544977698869 * 1 := rfl
  have hBridge22 : (q11EdgeS002G031082F01AtanReduced * ((q11EdgeS002G031082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G031082F01AtanReduced * ((q11EdgeS002G031082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31330561544977698869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31330561544977698869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1570546578000000000 : Int) * 1 * (31330561544977698869 : Int) = (1570546578000000000 : Int) * 31330561544977698869 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082F01AtanReduced - ((q11EdgeS002G031082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082F01AtanReduced * ((q11EdgeS002G031082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1570546578000000000) (31330561544977698869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G031082F01AtanRatio = N3.frac (1570546578000000000) (31330561544977698869) := rfl
  have hInt35 : (31330561544977698869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (31330561544977698869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1570546578000000000 : Int) * 31330561544977698869 = (1570546578000000000 : Int) * 31330561544977698869 := rfl
  have hBridge38 : ((q11EdgeS002G031082F01AtanReduced - ((q11EdgeS002G031082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082F01AtanReduced * ((q11EdgeS002G031082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G031082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G031082F01AtanDown_exact : rdn q11EdgeS002G031082F01AtanRatio = q11EdgeS002G031082F01AtanDown := by
  have hBridge1 : q11EdgeS002G031082F01AtanRatio = N3.frac (1570546578000000000) (31330561544977698869) := rfl
  have hInt2 : 0 < (31330561544977698869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (55116606256 : Int) * 31330561544977698869 ≤ (1570546578000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20895687664390475536 rfl
  have hInt4 : (1570546578000000000 : Int) * 1099511627776 < ((55116606256 : Int)+1) * 31330561544977698869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10434873880587223332 rfl
  have hBridge5 : (rdn q11EdgeS002G031082F01AtanRatio) = N3.frac (55116606256) 1099511627776 := root129_rdn_cert (55116606256 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082F01AtanDown = N3.frac (3444787891) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55116606256 : Int) * 68719476736 = (3444787891 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G031082F01AtanRatio) = q11EdgeS002G031082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G031082F01AtanUp_exact : rup q11EdgeS002G031082F01AtanRatio = q11EdgeS002G031082F01AtanUp := by
  have hBridge1 : q11EdgeS002G031082F01AtanRatio = N3.frac (1570546578000000000) (31330561544977698869) := rfl
  have hInt2 : 0 < (31330561544977698869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((55116606257 : Int)-1) * 31330561544977698869 < (1570546578000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20895687664390475535 rfl
  have hInt4 : (1570546578000000000 : Int) * 1099511627776 ≤ (55116606257 : Int) * 31330561544977698869 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10434873880587223333 rfl
  have hBridge5 : (rup q11EdgeS002G031082F01AtanRatio) = N3.frac (55116606257) 1099511627776 := root129_rup_cert (55116606257 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082F01AtanUp = N3.frac (55116606257) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55116606257 : Int) * 1099511627776 = (55116606257 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G031082F01AtanRatio) = q11EdgeS002G031082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G031082F01AtanH0 : Rat := ((8130894054720137998645528813726489031413913936046235682858041681451732660113745811824244994964118387686228244013 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS002G031082F01AtanH1 : Rat := ((573543850822647784677492378920263394019142403126931024143929268762421480497361311133875867 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS002G031082F01AtanH2 : Rat := ((72850680178153505349912927338453815659410605349392216199301686788573 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS002G031082F01AtanH3 : Rat := ((2203467699825080428244251018041237275832441775 : Rat) / (693 * 2 ^ 144))
def q11EdgeS002G031082F01AtanH4 : Rat := ((51839232239040275299727 : Rat) / (99 * 2 ^ 72))
def q11EdgeS002G031082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082F01AtanP1 : Rat := ((11866563613980227881 : Rat) / (1 * 2 ^ 72))
def q11EdgeS002G031082F01AtanP2 : Rat := ((140815332004639486780206234804689750161 : Rat) / (1 * 2 ^ 144))
def q11EdgeS002G031082F01AtanP3 : Rat := ((1670994095056800395512209080864554621300172974355736438841 : Rat) / (1 * 2 ^ 216))
def q11EdgeS002G031082F01AtanP4 : Rat := ((19828957727576845742550228802568393067536447392541590162555001362172599525921 : Rat) / (1 * 2 ^ 288))
def q11EdgeS002G031082F01AtanP5 : Rat := ((235301588273215461565601737700266536434316241473789103129992952404934538691109749702128146403401 : Rat) / (1 * 2 ^ 360))
def q11EdgeS002G031082F01AtanP6 : Rat := ((2792221265714695275992358033990439915488845955752006369502015387556840497759686439209710474262692580187276533423281 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS002G031082F01AtanH6_exact : hsum (-q11EdgeS002G031082F01AtanDown ^ 2) 6 0 = q11EdgeS002G031082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G031082F01AtanDown = N3.frac (3444787891) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3444787891 : Int) * (3444787891 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11866563613980227881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F01AtanDown ^ 2) = (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) := pow_two q11EdgeS002G031082F01AtanDown
  have hBridge8 : (q11EdgeS002G031082F01AtanDown ^ 2) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F01AtanDown ^ 2)) = N3.frac (-11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G031082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G031082F01AtanH5_exact : hsum (-q11EdgeS002G031082F01AtanDown ^ 2) 5 1 = q11EdgeS002G031082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G031082F01AtanDown = N3.frac (3444787891) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3444787891 : Int) * (3444787891 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11866563613980227881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F01AtanDown ^ 2) = (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) := pow_two q11EdgeS002G031082F01AtanDown
  have hBridge8 : (q11EdgeS002G031082F01AtanDown ^ 2) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F01AtanDown ^ 2)) = N3.frac (-11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11866563613980227881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F01AtanDown ^ 2)) * q11EdgeS002G031082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082F01AtanDown ^ 2)) * q11EdgeS002G031082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082F01AtanDown ^ 2)) * q11EdgeS002G031082F01AtanH6)) = q11EdgeS002G031082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F01AtanDown ^ 2) 5 0 q11EdgeS002G031082F01AtanH6 q11EdgeS002G031082F01AtanH5 q11EdgeS002G031082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3218677b942e4c53 : q11EdgeS002G031082F01AtanH4 = N3.frac (51839232239040275299727) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G031082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F01AtanH4_exact : hsum (-q11EdgeS002G031082F01AtanDown ^ 2) 4 2 = q11EdgeS002G031082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G031082F01AtanDown = N3.frac (3444787891) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3444787891 : Int) * (3444787891 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11866563613980227881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F01AtanDown ^ 2) = (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) := pow_two q11EdgeS002G031082F01AtanDown
  have hBridge8 : (q11EdgeS002G031082F01AtanDown ^ 2) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F01AtanDown ^ 2)) = N3.frac (-11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F01AtanH4 = N3.frac (51839232239040275299727) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_3218677b942e4c53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11866563613980227881 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-11866563613980227881 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F01AtanDown ^ 2)) * q11EdgeS002G031082F01AtanH5) = N3.frac (-11866563613980227881) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-11866563613980227881 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51839232239040275299727 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082F01AtanDown ^ 2)) * q11EdgeS002G031082F01AtanH5)) = N3.frac (51839232239040275299727) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51839232239040275299727 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51839232239040275299727 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082F01AtanDown ^ 2)) * q11EdgeS002G031082F01AtanH5)) = q11EdgeS002G031082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F01AtanDown ^ 2) 4 1 q11EdgeS002G031082F01AtanH5 q11EdgeS002G031082F01AtanH4 q11EdgeS002G031082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3fce6bd4aafbacc7 : q11EdgeS002G031082F01AtanH3 = N3.frac (2203467699825080428244251018041237275832441775) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G031082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F01AtanH3_exact : hsum (-q11EdgeS002G031082F01AtanDown ^ 2) 3 3 = q11EdgeS002G031082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G031082F01AtanDown = N3.frac (3444787891) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3444787891 : Int) * (3444787891 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11866563613980227881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F01AtanDown ^ 2) = (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) := pow_two q11EdgeS002G031082F01AtanDown
  have hBridge8 : (q11EdgeS002G031082F01AtanDown ^ 2) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F01AtanDown ^ 2)) = N3.frac (-11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F01AtanH3 = N3.frac (2203467699825080428244251018041237275832441775) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_3fce6bd4aafbacc7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F01AtanH4 = N3.frac (51839232239040275299727) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_3218677b942e4c53
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11866563613980227881 : Int) * (51839232239040275299727 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-615153547064466109683584421564359037088487 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F01AtanDown ^ 2)) * q11EdgeS002G031082F01AtanH4) = N3.frac (-615153547064466109683584421564359037088487) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-615153547064466109683584421564359037088487 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2203467699825080428244251018041237275832441775 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082F01AtanDown ^ 2)) * q11EdgeS002G031082F01AtanH4)) = N3.frac (2203467699825080428244251018041237275832441775) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2203467699825080428244251018041237275832441775 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2203467699825080428244251018041237275832441775 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082F01AtanDown ^ 2)) * q11EdgeS002G031082F01AtanH4)) = q11EdgeS002G031082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F01AtanDown ^ 2) 3 2 q11EdgeS002G031082F01AtanH4 q11EdgeS002G031082F01AtanH3 q11EdgeS002G031082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_38a2575b8f316c5a : q11EdgeS002G031082F01AtanH2 = N3.frac (72850680178153505349912927338453815659410605349392216199301686788573) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G031082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F01AtanH2_exact : hsum (-q11EdgeS002G031082F01AtanDown ^ 2) 2 4 = q11EdgeS002G031082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G031082F01AtanDown = N3.frac (3444787891) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3444787891 : Int) * (3444787891 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11866563613980227881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F01AtanDown ^ 2) = (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) := pow_two q11EdgeS002G031082F01AtanDown
  have hBridge8 : (q11EdgeS002G031082F01AtanDown ^ 2) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F01AtanDown ^ 2)) = N3.frac (-11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F01AtanH2 = N3.frac (72850680178153505349912927338453815659410605349392216199301686788573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_38a2575b8f316c5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F01AtanH3 = N3.frac (2203467699825080428244251018041237275832441775) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_3fce6bd4aafbacc7
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11866563613980227881 : Int) * (2203467699825080428244251018041237275832441775 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-26147589631325006348853169265958787516739152637663579987164128775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F01AtanDown ^ 2)) * q11EdgeS002G031082F01AtanH3) = N3.frac (-26147589631325006348853169265958787516739152637663579987164128775) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-26147589631325006348853169265958787516739152637663579987164128775 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72850680178153505349912927338453815659410605349392216199301686788573 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082F01AtanDown ^ 2)) * q11EdgeS002G031082F01AtanH3)) = N3.frac (72850680178153505349912927338453815659410605349392216199301686788573) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72850680178153505349912927338453815659410605349392216199301686788573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72850680178153505349912927338453815659410605349392216199301686788573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082F01AtanDown ^ 2)) * q11EdgeS002G031082F01AtanH3)) = q11EdgeS002G031082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F01AtanDown ^ 2) 2 3 q11EdgeS002G031082F01AtanH3 q11EdgeS002G031082F01AtanH2 q11EdgeS002G031082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_223bf9d71f5972d9 : q11EdgeS002G031082F01AtanH1 = N3.frac (573543850822647784677492378920263394019142403126931024143929268762421480497361311133875867) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G031082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F01AtanH1_exact : hsum (-q11EdgeS002G031082F01AtanDown ^ 2) 1 5 = q11EdgeS002G031082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G031082F01AtanDown = N3.frac (3444787891) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3444787891 : Int) * (3444787891 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11866563613980227881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F01AtanDown ^ 2) = (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) := pow_two q11EdgeS002G031082F01AtanDown
  have hBridge8 : (q11EdgeS002G031082F01AtanDown ^ 2) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F01AtanDown ^ 2)) = N3.frac (-11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F01AtanH1 = N3.frac (573543850822647784677492378920263394019142403126931024143929268762421480497361311133875867) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_223bf9d71f5972d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F01AtanH2 = N3.frac (72850680178153505349912927338453815659410605349392216199301686788573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_38a2575b8f316c5a
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11866563613980227881 : Int) * (72850680178153505349912927338453815659410605349392216199301686788573 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-864487230655787011974117689314676296884451044005589499806624549177738552114737606803813 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F01AtanDown ^ 2)) * q11EdgeS002G031082F01AtanH2) = N3.frac (-864487230655787011974117689314676296884451044005589499806624549177738552114737606803813) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-864487230655787011974117689314676296884451044005589499806624549177738552114737606803813 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (573543850822647784677492378920263394019142403126931024143929268762421480497361311133875867 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082F01AtanDown ^ 2)) * q11EdgeS002G031082F01AtanH2)) = N3.frac (573543850822647784677492378920263394019142403126931024143929268762421480497361311133875867) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (573543850822647784677492378920263394019142403126931024143929268762421480497361311133875867 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (573543850822647784677492378920263394019142403126931024143929268762421480497361311133875867 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082F01AtanDown ^ 2)) * q11EdgeS002G031082F01AtanH2)) = q11EdgeS002G031082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F01AtanDown ^ 2) 1 4 q11EdgeS002G031082F01AtanH2 q11EdgeS002G031082F01AtanH1 q11EdgeS002G031082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ea1bc406711e724b : q11EdgeS002G031082F01AtanH0 = N3.frac (8130894054720137998645528813726489031413913936046235682858041681451732660113745811824244994964118387686228244013) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G031082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F01AtanH0_exact : hsum (-q11EdgeS002G031082F01AtanDown ^ 2) 0 6 = q11EdgeS002G031082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G031082F01AtanDown = N3.frac (3444787891) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3444787891 : Int) * (3444787891 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11866563613980227881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F01AtanDown ^ 2) = (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) := pow_two q11EdgeS002G031082F01AtanDown
  have hBridge8 : (q11EdgeS002G031082F01AtanDown ^ 2) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F01AtanDown ^ 2)) = N3.frac (-11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F01AtanH0 = N3.frac (8130894054720137998645528813726489031413913936046235682858041681451732660113745811824244994964118387686228244013) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_ea1bc406711e724b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F01AtanH1 = N3.frac (573543850822647784677492378920263394019142403126931024143929268762421480497361311133875867) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_223bf9d71f5972d9
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11866563613980227881 : Int) * (573543850822647784677492378920263394019142403126931024143929268762421480497361311133875867 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-6805994591194135991521454148563768442826095921092669142721534907371611908372444777472034439105168319426447827 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F01AtanDown ^ 2)) * q11EdgeS002G031082F01AtanH1) = N3.frac (-6805994591194135991521454148563768442826095921092669142721534907371611908372444777472034439105168319426447827) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-6805994591194135991521454148563768442826095921092669142721534907371611908372444777472034439105168319426447827 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8130894054720137998645528813726489031413913936046235682858041681451732660113745811824244994964118387686228244013 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082F01AtanDown ^ 2)) * q11EdgeS002G031082F01AtanH1)) = N3.frac (8130894054720137998645528813726489031413913936046235682858041681451732660113745811824244994964118387686228244013) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8130894054720137998645528813726489031413913936046235682858041681451732660113745811824244994964118387686228244013 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8130894054720137998645528813726489031413913936046235682858041681451732660113745811824244994964118387686228244013 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082F01AtanDown ^ 2)) * q11EdgeS002G031082F01AtanH1)) = q11EdgeS002G031082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F01AtanDown ^ 2) 0 5 q11EdgeS002G031082F01AtanH1 q11EdgeS002G031082F01AtanH0 q11EdgeS002G031082F01AtanH1_exact hBridge33
theorem q11EdgeS002G031082F01AtanP0_exact : (q11EdgeS002G031082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G031082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G031082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d527cbe1585a40dc : q11EdgeS002G031082F01AtanP1 = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G031082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F01AtanP1_exact : (q11EdgeS002G031082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G031082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G031082F01AtanP1 = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_d527cbe1585a40dc
  have hBridge2 : q11EdgeS002G031082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082F01AtanDown = N3.frac (3444787891) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3444787891 : Int) * (3444787891 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11866563613980227881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F01AtanDown ^ 2) = (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) := pow_two q11EdgeS002G031082F01AtanDown
  have hBridge10 : (q11EdgeS002G031082F01AtanDown ^ 2) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11866563613980227881 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11866563613980227881 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F01AtanP0 * (q11EdgeS002G031082F01AtanDown ^ 2)) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11866563613980227881 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (11866563613980227881 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F01AtanP0 * (q11EdgeS002G031082F01AtanDown ^ 2)) = q11EdgeS002G031082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F01AtanDown ^ 2) 0 q11EdgeS002G031082F01AtanP0 q11EdgeS002G031082F01AtanP1 q11EdgeS002G031082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3840354c8f0e0c31 : q11EdgeS002G031082F01AtanP2 = N3.frac (140815332004639486780206234804689750161) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G031082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F01AtanP2_exact : (q11EdgeS002G031082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G031082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G031082F01AtanP2 = N3.frac (140815332004639486780206234804689750161) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_3840354c8f0e0c31
  have hBridge2 : q11EdgeS002G031082F01AtanP1 = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_d527cbe1585a40dc
  have hBridge3 : q11EdgeS002G031082F01AtanDown = N3.frac (3444787891) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3444787891 : Int) * (3444787891 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11866563613980227881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F01AtanDown ^ 2) = (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) := pow_two q11EdgeS002G031082F01AtanDown
  have hBridge10 : (q11EdgeS002G031082F01AtanDown ^ 2) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11866563613980227881 : Int) * (11866563613980227881 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (140815332004639486780206234804689750161 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F01AtanP1 * (q11EdgeS002G031082F01AtanDown ^ 2)) = N3.frac (140815332004639486780206234804689750161) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (140815332004639486780206234804689750161 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (140815332004639486780206234804689750161 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F01AtanP1 * (q11EdgeS002G031082F01AtanDown ^ 2)) = q11EdgeS002G031082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F01AtanDown ^ 2) 1 q11EdgeS002G031082F01AtanP1 q11EdgeS002G031082F01AtanP2 q11EdgeS002G031082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c025be1d9672a379 : q11EdgeS002G031082F01AtanP3 = N3.frac (1670994095056800395512209080864554621300172974355736438841) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G031082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F01AtanP3_exact : (q11EdgeS002G031082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G031082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G031082F01AtanP3 = N3.frac (1670994095056800395512209080864554621300172974355736438841) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c025be1d9672a379
  have hBridge2 : q11EdgeS002G031082F01AtanP2 = N3.frac (140815332004639486780206234804689750161) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_3840354c8f0e0c31
  have hBridge3 : q11EdgeS002G031082F01AtanDown = N3.frac (3444787891) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3444787891 : Int) * (3444787891 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11866563613980227881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F01AtanDown ^ 2) = (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) := pow_two q11EdgeS002G031082F01AtanDown
  have hBridge10 : (q11EdgeS002G031082F01AtanDown ^ 2) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (140815332004639486780206234804689750161 : Int) * (11866563613980227881 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (1670994095056800395512209080864554621300172974355736438841 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F01AtanP2 * (q11EdgeS002G031082F01AtanDown ^ 2)) = N3.frac (1670994095056800395512209080864554621300172974355736438841) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1670994095056800395512209080864554621300172974355736438841 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (1670994095056800395512209080864554621300172974355736438841 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F01AtanP2 * (q11EdgeS002G031082F01AtanDown ^ 2)) = q11EdgeS002G031082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F01AtanDown ^ 2) 2 q11EdgeS002G031082F01AtanP2 q11EdgeS002G031082F01AtanP3 q11EdgeS002G031082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8e8a1d940e69a6b2 : q11EdgeS002G031082F01AtanP4 = N3.frac (19828957727576845742550228802568393067536447392541590162555001362172599525921) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G031082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F01AtanP4_exact : (q11EdgeS002G031082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G031082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G031082F01AtanP4 = N3.frac (19828957727576845742550228802568393067536447392541590162555001362172599525921) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_8e8a1d940e69a6b2
  have hBridge2 : q11EdgeS002G031082F01AtanP3 = N3.frac (1670994095056800395512209080864554621300172974355736438841) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c025be1d9672a379
  have hBridge3 : q11EdgeS002G031082F01AtanDown = N3.frac (3444787891) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3444787891 : Int) * (3444787891 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11866563613980227881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F01AtanDown ^ 2) = (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) := pow_two q11EdgeS002G031082F01AtanDown
  have hBridge10 : (q11EdgeS002G031082F01AtanDown ^ 2) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1670994095056800395512209080864554621300172974355736438841 : Int) * (11866563613980227881 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (19828957727576845742550228802568393067536447392541590162555001362172599525921 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F01AtanP3 * (q11EdgeS002G031082F01AtanDown ^ 2)) = N3.frac (19828957727576845742550228802568393067536447392541590162555001362172599525921) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19828957727576845742550228802568393067536447392541590162555001362172599525921 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (19828957727576845742550228802568393067536447392541590162555001362172599525921 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F01AtanP3 * (q11EdgeS002G031082F01AtanDown ^ 2)) = q11EdgeS002G031082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F01AtanDown ^ 2) 3 q11EdgeS002G031082F01AtanP3 q11EdgeS002G031082F01AtanP4 q11EdgeS002G031082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9b1daca2b53e8356 : q11EdgeS002G031082F01AtanP5 = N3.frac (235301588273215461565601737700266536434316241473789103129992952404934538691109749702128146403401) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G031082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F01AtanP5_exact : (q11EdgeS002G031082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G031082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G031082F01AtanP5 = N3.frac (235301588273215461565601737700266536434316241473789103129992952404934538691109749702128146403401) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_9b1daca2b53e8356
  have hBridge2 : q11EdgeS002G031082F01AtanP4 = N3.frac (19828957727576845742550228802568393067536447392541590162555001362172599525921) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_8e8a1d940e69a6b2
  have hBridge3 : q11EdgeS002G031082F01AtanDown = N3.frac (3444787891) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3444787891 : Int) * (3444787891 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11866563613980227881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F01AtanDown ^ 2) = (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) := pow_two q11EdgeS002G031082F01AtanDown
  have hBridge10 : (q11EdgeS002G031082F01AtanDown ^ 2) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19828957727576845742550228802568393067536447392541590162555001362172599525921 : Int) * (11866563613980227881 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (235301588273215461565601737700266536434316241473789103129992952404934538691109749702128146403401 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F01AtanP4 * (q11EdgeS002G031082F01AtanDown ^ 2)) = N3.frac (235301588273215461565601737700266536434316241473789103129992952404934538691109749702128146403401) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (235301588273215461565601737700266536434316241473789103129992952404934538691109749702128146403401 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (235301588273215461565601737700266536434316241473789103129992952404934538691109749702128146403401 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F01AtanP4 * (q11EdgeS002G031082F01AtanDown ^ 2)) = q11EdgeS002G031082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F01AtanDown ^ 2) 4 q11EdgeS002G031082F01AtanP4 q11EdgeS002G031082F01AtanP5 q11EdgeS002G031082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8cdca95767722998 : q11EdgeS002G031082F01AtanP6 = N3.frac (2792221265714695275992358033990439915488845955752006369502015387556840497759686439209710474262692580187276533423281) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS002G031082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F01AtanP6_exact : (q11EdgeS002G031082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G031082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G031082F01AtanP6 = N3.frac (2792221265714695275992358033990439915488845955752006369502015387556840497759686439209710474262692580187276533423281) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_8cdca95767722998
  have hBridge2 : q11EdgeS002G031082F01AtanP5 = N3.frac (235301588273215461565601737700266536434316241473789103129992952404934538691109749702128146403401) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_9b1daca2b53e8356
  have hBridge3 : q11EdgeS002G031082F01AtanDown = N3.frac (3444787891) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3444787891 : Int) * (3444787891 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (11866563613980227881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F01AtanDown ^ 2) = (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanDown) := pow_two q11EdgeS002G031082F01AtanDown
  have hBridge10 : (q11EdgeS002G031082F01AtanDown ^ 2) = N3.frac (11866563613980227881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (235301588273215461565601737700266536434316241473789103129992952404934538691109749702128146403401 : Int) * (11866563613980227881 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (2792221265714695275992358033990439915488845955752006369502015387556840497759686439209710474262692580187276533423281 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F01AtanP5 * (q11EdgeS002G031082F01AtanDown ^ 2)) = N3.frac (2792221265714695275992358033990439915488845955752006369502015387556840497759686439209710474262692580187276533423281) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2792221265714695275992358033990439915488845955752006369502015387556840497759686439209710474262692580187276533423281 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (2792221265714695275992358033990439915488845955752006369502015387556840497759686439209710474262692580187276533423281 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F01AtanP5 * (q11EdgeS002G031082F01AtanDown ^ 2)) = q11EdgeS002G031082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F01AtanDown ^ 2) 5 q11EdgeS002G031082F01AtanP5 q11EdgeS002G031082F01AtanP6 q11EdgeS002G031082F01AtanP5_exact hBridge19
def q11EdgeS002G031082F01AtanSeries : QI := ⟨((1719506525244203592345272752864358636275776265225598655063963109474262632396552037251796179858948638145529686155657782775963192335332776897474469 : Rat) / (45045 * 2 ^ 468)), ((1719506525275427385595158114729648983136066857286880678407585488877516246038569590014052492250202232989641409876521563813211930521069714524541019 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G031082F01AtanShifted : QI := ⟨((1719506525244203592345272752864358636275776265225598655063963109474262632396552037251796179858948638145529686155657782775963192335332776897474469 : Rat) / (45045 * 2 ^ 468)), ((1719506525275427385595158114729648983136066857286880678407585488877516246038569590014052492250202232989641409876521563813211930521069714524541019 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G031082F01AtanPositive : QI := ⟨((995774598303748753763356752166396318704700909437488815069196902357231715520858508582849103884435499777394822808103300412366864426038325547328246462133782024017 : Rat) / (859165191650390625 * 2 ^ 468)), ((995774598304344300360294687311247063622003630157265755828597298418908479119339503965710460160663855190106573349093370974864776643764312642537512796544388460719 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS002G031082F01AtanValue : QI := ⟨((418009579223 : Rat) / 274877906944), ((836019158447 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_52b1bd9d0cc00aa0 : q11EdgeS002G031082F01AtanSeries.lo = N3.frac (1719506525244203592345272752864358636275776265225598655063963109474262632396552037251796179858948638145529686155657782775963192335332776897474469) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G031082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cde248ef3e8d11ee : q11EdgeS002G031082F01AtanSeries.hi = N3.frac (1719506525275427385595158114729648983136066857286880678407585488877516246038569590014052492250202232989641409876521563813211930521069714524541019) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G031082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F01AtanSeries_exact : atser q11EdgeS002G031082F01AtanRatio = q11EdgeS002G031082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G031082F01AtanRatio q11EdgeS002G031082F01AtanDown q11EdgeS002G031082F01AtanUp q11EdgeS002G031082F01AtanH0 q11EdgeS002G031082F01AtanP6 q11EdgeS002G031082F01AtanSeries
    q11EdgeS002G031082F01AtanDown_exact q11EdgeS002G031082F01AtanUp_exact q11EdgeS002G031082F01AtanH0_exact q11EdgeS002G031082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F01AtanDown = N3.frac (3444787891) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G031082F01AtanUp = N3.frac (55116606257) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G031082F01AtanH0 = N3.frac (8130894054720137998645528813726489031413913936046235682858041681451732660113745811824244994964118387686228244013) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_ea1bc406711e724b
  have hBridge7 : q11EdgeS002G031082F01AtanP6 = N3.frac (2792221265714695275992358033990439915488845955752006369502015387556840497759686439209710474262692580187276533423281) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_8cdca95767722998
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (3444787891 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3444787891 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G031082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3444787891 : Int) * (8130894054720137998645528813726489031413913936046235682858041681451732660113745811824244994964118387686228244013 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (28009205382703822771583092058816604001358969335808221096441498256238207968529050255224123778869751001391962562438175646583 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanH0) = N3.frac (28009205382703822771583092058816604001358969335808221096441498256238207968529050255224123778869751001391962562438175646583) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3444787891 : Int) * (2792221265714695275992358033990439915488845955752006369502015387556840497759686439209710474262692580187276533423281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (9618610005126675747493377964026833830639039893938833340615414307151476220900980473746518251355990553284676714604975166290371 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanP6) = N3.frac (9618610005126675747493377964026833830639039893938833340615414307151476220900980473746518251355990553284676714604975166290371) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9618610005126675747493377964026833830639039893938833340615414307151476220900980473746518251355990553284676714604975166290371 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (9618610005126675747493377964026833830639039893938833340615414307151476220900980473746518251355990553284676714604975166290371 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanP6) / (13 : Rat)) = N3.frac (9618610005126675747493377964026833830639039893938833340615414307151476220900980473746518251355990553284676714604975166290371) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((28009205382703822771583092058816604001358969335808221096441498256238207968529050255224123778869751001391962562438175646583 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (9618610005126675747493377964026833830639039893938833340615414307151476220900980473746518251355990553284676714604975166290371 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1719506525244203592345272752864358636275776265225598655063963109474262632396552037251796179858948638145529686155657782775963192335332776897474469 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanH0) - ((q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanP6) / (13 : Rat))) = N3.frac (1719506525244203592345272752864358636275776265225598655063963109474262632396552037251796179858948638145529686155657782775963192335332776897474469) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((28009205382703822771583092058816604001358969335808221096441498256238207968529050255224123778869751001391962562438175646583 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (9618610005126675747493377964026833830639039893938833340615414307151476220900980473746518251355990553284676714604975166290371 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1719506525244203659002240088392221566404885555931557101392509574470377682861373185811526390702743321208901168052672317038772824547810679289745499 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanH0) + ((q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanP6) / (13 : Rat))) = N3.frac (1719506525244203659002240088392221566404885555931557101392509574470377682861373185811526390702743321208901168052672317038772824547810679289745499) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((55116606257 : Int) * 68719476736 - (3444787891 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS002G031082F01AtanUp - q11EdgeS002G031082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1719506525244203659002240088392221566404885555931557101392509574470377682861373185811526390702743321208901168052672317038772824547810679289745499 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1719506525275427385595158114729648983136066857286880678407585488877516246038569590014052492250202232989641409876521563813211930521069714524541019 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanH0) + ((q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G031082F01AtanUp - q11EdgeS002G031082F01AtanDown)) = N3.frac (1719506525275427385595158114729648983136066857286880678407585488877516246038569590014052492250202232989641409876521563813211930521069714524541019) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G031082F01AtanSeries.lo = N3.frac (1719506525244203592345272752864358636275776265225598655063963109474262632396552037251796179858948638145529686155657782775963192335332776897474469) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_52b1bd9d0cc00aa0
  have hBridge52 : q11EdgeS002G031082F01AtanSeries.hi = N3.frac (1719506525275427385595158114729648983136066857286880678407585488877516246038569590014052492250202232989641409876521563813211930521069714524541019) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cde248ef3e8d11ee
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1719506525244203592345272752864358636275776265225598655063963109474262632396552037251796179858948638145529686155657782775963192335332776897474469 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1719506525244203592345272752864358636275776265225598655063963109474262632396552037251796179858948638145529686155657782775963192335332776897474469 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanH0) - ((q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanP6) / (13 : Rat))) = q11EdgeS002G031082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1719506525275427385595158114729648983136066857286880678407585488877516246038569590014052492250202232989641409876521563813211930521069714524541019 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1719506525275427385595158114729648983136066857286880678407585488877516246038569590014052492250202232989641409876521563813211930521069714524541019 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanH0) + ((q11EdgeS002G031082F01AtanDown * q11EdgeS002G031082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G031082F01AtanUp - q11EdgeS002G031082F01AtanDown)) = q11EdgeS002G031082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_130d944867eb4c52 : q11EdgeS002G031082F01AtanShifted.lo = N3.frac (1719506525244203592345272752864358636275776265225598655063963109474262632396552037251796179858948638145529686155657782775963192335332776897474469) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G031082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d7d6687142630b9 : q11EdgeS002G031082F01AtanShifted.hi = N3.frac (1719506525275427385595158114729648983136066857286880678407585488877516246038569590014052492250202232989641409876521563813211930521069714524541019) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G031082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F01AtanShifted_exact : atanS q11EdgeS002G031082F01AtanReduced = q11EdgeS002G031082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G031082F01AtanReduced q11EdgeS002G031082F01AtanRatio q11EdgeS002G031082F01AtanIndex q11EdgeS002G031082F01AtanSeries q11EdgeS002G031082F01AtanShifted
    q11EdgeS002G031082F01AtanIndex_exact q11EdgeS002G031082F01AtanRatio_exact q11EdgeS002G031082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F01AtanSeries.lo = N3.frac (1719506525244203592345272752864358636275776265225598655063963109474262632396552037251796179858948638145529686155657782775963192335332776897474469) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_52b1bd9d0cc00aa0
  have hBridge5 : q11EdgeS002G031082F01AtanSeries.hi = N3.frac (1719506525275427385595158114729648983136066857286880678407585488877516246038569590014052492250202232989641409876521563813211930521069714524541019) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cde248ef3e8d11ee
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (1719506525244203592345272752864358636275776265225598655063963109474262632396552037251796179858948638145529686155657782775963192335332776897474469 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1719506525244203592345272752864358636275776265225598655063963109474262632396552037251796179858948638145529686155657782775963192335332776897474469 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G031082F01AtanSeries.lo) = N3.frac (1719506525244203592345272752864358636275776265225598655063963109474262632396552037251796179858948638145529686155657782775963192335332776897474469) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (1719506525275427385595158114729648983136066857286880678407585488877516246038569590014052492250202232989641409876521563813211930521069714524541019 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1719506525275427385595158114729648983136066857286880678407585488877516246038569590014052492250202232989641409876521563813211930521069714524541019 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G031082F01AtanSeries.hi) = N3.frac (1719506525275427385595158114729648983136066857286880678407585488877516246038569590014052492250202232989641409876521563813211930521069714524541019) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G031082F01AtanShifted.lo = N3.frac (1719506525244203592345272752864358636275776265225598655063963109474262632396552037251796179858948638145529686155657782775963192335332776897474469) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_130d944867eb4c52
  have hBridge17 : q11EdgeS002G031082F01AtanShifted.hi = N3.frac (1719506525275427385595158114729648983136066857286880678407585488877516246038569590014052492250202232989641409876521563813211930521069714524541019) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0d7d6687142630b9
  have hInt18 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1719506525244203592345272752864358636275776265225598655063963109474262632396552037251796179858948638145529686155657782775963192335332776897474469 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1719506525244203592345272752864358636275776265225598655063963109474262632396552037251796179858948638145529686155657782775963192335332776897474469 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G031082F01AtanSeries.lo) = q11EdgeS002G031082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1719506525275427385595158114729648983136066857286880678407585488877516246038569590014052492250202232989641409876521563813211930521069714524541019 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1719506525275427385595158114729648983136066857286880678407585488877516246038569590014052492250202232989641409876521563813211930521069714524541019 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G031082F01AtanSeries.hi) = q11EdgeS002G031082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G031082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1f703e2ccb7ca5e6 : q11EdgeS002G031082F01AtanPositive.lo = N3.frac (995774598303748753763356752166396318704700909437488815069196902357231715520858508582849103884435499777394822808103300412366864426038325547328246462133782024017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G031082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82557b7ebd890214 : q11EdgeS002G031082F01AtanPositive.hi = N3.frac (995774598304344300360294687311247063622003630157265755828597298418908479119339503965710460160663855190106573349093370974864776643764312642537512796544388460719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G031082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F01AtanPositive_exact : atanP q11EdgeS002G031082F01AtanMagnitude = q11EdgeS002G031082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G031082F01AtanMagnitude q11EdgeS002G031082F01AtanReduced q11EdgeS002G031082F01AtanShifted q11EdgeS002G031082F01AtanPositive
    q11EdgeS002G031082F01AtanReduced_exact q11EdgeS002G031082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F01AtanMagnitude = N3.frac (31330561544977698869) (1570546578000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt7 : (1 : Int) * 1570546578000000000 < (31330561544977698869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29760014966977698868 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G031082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G031082F01AtanShifted.lo = N3.frac (1719506525244203592345272752864358636275776265225598655063963109474262632396552037251796179858948638145529686155657782775963192335332776897474469) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_130d944867eb4c52
  have hBridge24 : q11EdgeS002G031082F01AtanShifted.hi = N3.frac (1719506525275427385595158114729648983136066857286880678407585488877516246038569590014052492250202232989641409876521563813211930521069714524541019) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0d7d6687142630b9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (1719506525275427385595158114729648983136066857286880678407585488877516246038569590014052492250202232989641409876521563813211930521069714524541019 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (995774598303748753763356752166396318704700909437488815069196902357231715520858508582849103884435499777394822808103300412366864426038325547328246462133782024017 : Int) * 100000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082F01AtanShifted.hi) = N3.frac (995774598303748753763356752166396318704700909437488815069196902357231715520858508582849103884435499777394822808103300412366864426038325547328246462133782024017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (1719506525244203592345272752864358636275776265225598655063963109474262632396552037251796179858948638145529686155657782775963192335332776897474469 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (995774598304344300360294687311247063622003630157265755828597298418908479119339503965710460160663855190106573349093370974864776643764312642537512796544388460719 : Int) * 200000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082F01AtanShifted.lo) = N3.frac (995774598304344300360294687311247063622003630157265755828597298418908479119339503965710460160663855190106573349093370974864776643764312642537512796544388460719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G031082F01AtanPositive.lo = N3.frac (995774598303748753763356752166396318704700909437488815069196902357231715520858508582849103884435499777394822808103300412366864426038325547328246462133782024017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1f703e2ccb7ca5e6
  have hBridge46 : q11EdgeS002G031082F01AtanPositive.hi = N3.frac (995774598304344300360294687311247063622003630157265755828597298418908479119339503965710460160663855190106573349093370974864776643764312642537512796544388460719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_82557b7ebd890214
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (995774598303748753763356752166396318704700909437488815069196902357231715520858508582849103884435499777394822808103300412366864426038325547328246462133782024017 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (995774598303748753763356752166396318704700909437488815069196902357231715520858508582849103884435499777394822808103300412366864426038325547328246462133782024017 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082F01AtanShifted.hi) = q11EdgeS002G031082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (995774598304344300360294687311247063622003630157265755828597298418908479119339503965710460160663855190106573349093370974864776643764312642537512796544388460719 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (995774598304344300360294687311247063622003630157265755828597298418908479119339503965710460160663855190106573349093370974864776643764312642537512796544388460719 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082F01AtanShifted.lo) = q11EdgeS002G031082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G031082F01AtanValue_exact : atanI q11EdgeS002G031082F01AtanArgument = q11EdgeS002G031082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G031082F01AtanArgument q11EdgeS002G031082F01AtanMagnitude q11EdgeS002G031082F01AtanPositive q11EdgeS002G031082F01AtanValue
    q11EdgeS002G031082F01AtanMagnitude_exact q11EdgeS002G031082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F01AtanArgument = N3.frac (31330561544977698869) (1570546578000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt7 : (0 : Int) * 1570546578000000000 ≤ (31330561544977698869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31330561544977698869 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G031082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082F01AtanPositive.lo = N3.frac (995774598303748753763356752166396318704700909437488815069196902357231715520858508582849103884435499777394822808103300412366864426038325547328246462133782024017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1f703e2ccb7ca5e6
  have hBridge10 : q11EdgeS002G031082F01AtanPositive.hi = N3.frac (995774598304344300360294687311247063622003630157265755828597298418908479119339503965710460160663855190106573349093370974864776643764312642537512796544388460719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_82557b7ebd890214
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1672038316892 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (995774598303748753763356752166396318704700909437488815069196902357231715520858508582849103884435499777394822808103300412366864426038325547328246462133782024017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 607005067698259394543134306154334322871382365020479284684186527333943841694754209088771451301265713478785518254456102204795631673578946327627819506099596296192 rfl
  have hInt13 : (995774598303748753763356752166396318704700909437488815069196902357231715520858508582849103884435499777394822808103300412366864426038325547328246462133782024017 : Int) * 1099511627776 < ((1672038316892 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 47803939019652853152751512371968962127813136822725555823407993107894092966605980035794066286763882734905437460629097495525690933639997262772180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS002G031082F01AtanPositive.lo) = N3.frac (1672038316892) 1099511627776 := root129_rdn_cert (1672038316892 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1672038316894 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (995774598304344300360294687311247063622003630157265755828597298418908479119339503965710460160663855190106573349093370974864776643764312642537512796544388460719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 607006469196033595206409376217704003827653353175125491689910043013488421444024191767118887431393236871535657364550305617932501256270321443750464283618725330943 rfl
  have hInt17 : (995774598304344300360294687311247063622003630157265755828597298418908479119339503965710460160663855190106573349093370974864776643764312642537512796544388460719 : Int) * 1099511627776 ≤ (1672038316894 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 47802537521878652489476442308599281171542148668079348817684477428349513217335997357446630156636359342155298350534894082388821350948622146649535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS002G031082F01AtanPositive.hi) = N3.frac (1672038316894) 1099511627776 := root129_rup_cert (1672038316894 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G031082F01AtanValue.lo = N3.frac (418009579223) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G031082F01AtanValue.hi = N3.frac (836019158447) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1672038316892 : Int) * 274877906944 = (418009579223 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G031082F01AtanPositive.lo) = q11EdgeS002G031082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1672038316894 : Int) * 549755813888 = (836019158447 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G031082F01AtanPositive.hi) = q11EdgeS002G031082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G031082F01 : EV := ⟨⟨((1860809443287 : Rat) / 1099511627776), ((465202360823 : Rat) / 274877906944)⟩, ⟨((1494329570547 : Rat) / 1099511627776), ((373582392637 : Rat) / 274877906944)⟩, ⟨((418009579223 : Rat) / 274877906944), ((836019158447 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G031082F01AtU_exact : edge q11EdgeS002G031082F01U q11EdgeS002G031082Y = q11EdgeS002G031082F01 := by
  refine q11Edge082_exact q11EdgeS002G031082F01U q11EdgeS002G031082Y q11EdgeS002G031082F01LogArgument q11EdgeS002G031082F01AtanArgument q11EdgeS002G031082F01LogValue q11EdgeS002G031082F01AtanValue q11EdgeS002G031082F01
    q11EdgeS002G031082F01LogArgument_exact q11EdgeS002G031082F01AtanArgument_exact q11EdgeS002G031082F01LogValue_exact q11EdgeS002G031082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F01U = N3.frac (31330561544977698869) (8058795039989405000) := rfl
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
  have hInt18 : (0 : Int) * 8058795039989405000 ≤ (31330561544977698869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31330561544977698869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G031082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1611759007997881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1611759007997880 rfl
  have hInt22 : (0 : Int) * 1611759007997881 ≤ (314109315600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314109315600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G031082F01LogValue.lo = N3.frac (1494329570547) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G031082F01LogValue.hi = N3.frac (373582392637) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1494329570547 : Int) * (1099511627776 : Int) = (1494329570547 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F01LogValue.lo) = N3.frac (1494329570547) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (373582392637 : Int) * (274877906944 : Int) = (373582392637 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F01LogValue.hi) = N3.frac (373582392637) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G031082F01AtanValue.lo = N3.frac (418009579223) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G031082F01AtanValue.hi = N3.frac (836019158447) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1494329570547 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (394817942771 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F01LogValue.lo) - (1 : Rat)) = N3.frac (394817942771) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8860738852331905705343713280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31330561544977698869 : Int) * (394817942771 : Int) * (8860738852331905705343713280000 : Int) = (12369867855048298454532113425999 : Int) * 8058795039989405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F01LogValue.lo) - (1 : Rat))) = N3.frac (12369867855048298454532113425999) (8860738852331905705343713280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (3461226114192150666149888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (314109315600000 : Int) * (418009579223 : Int) * (3461226114192150666149888 : Int) = (1025786740968597732646875 : Int) * 1611759007997881 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G031082Y * q11EdgeS002G031082F01AtanValue.lo) = N3.frac (1025786740968597732646875) (3461226114192150666149888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8860738852331905705343713280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (3461226114192150666149888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8860738852331905705343713280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12369867855048298454532113425999 : Int) * 3461226114192150666149888 + (1025786740968597732646875 : Int) * 8860738852331905705343713280000) * (8860738852331905705343713280000 : Int) = (14995881911927908650108113425999 : Int) * 8860738852331905705343713280000 * 3461226114192150666149888 := rfl
  have hBridge57 : ((q11EdgeS002G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F01AtanValue.lo)) = N3.frac (14995881911927908650108113425999) (8860738852331905705343713280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((373582392637 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (98704485693 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F01LogValue.hi) - (1 : Rat)) = N3.frac (98704485693) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2215184713082976426335928320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (31330561544977698869 : Int) * (98704485693 : Int) * (2215184713082976426335928320000 : Int) = (3092466963769907254019272781217 : Int) * 8058795039989405000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F01LogValue.hi) - (1 : Rat))) = N3.frac (3092466963769907254019272781217) (2215184713082976426335928320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (6922452228384301332299776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (314109315600000 : Int) * (836019158447 : Int) * (6922452228384301332299776 : Int) = (2051573481939649444321875 : Int) * 1611759007997881 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G031082Y * q11EdgeS002G031082F01AtanValue.hi) = N3.frac (2051573481939649444321875) (6922452228384301332299776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2215184713082976426335928320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (6922452228384301332299776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2215184713082976426335928320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3092466963769907254019272781217 : Int) * 6922452228384301332299776 + (2051573481939649444321875 : Int) * 2215184713082976426335928320000) * (2215184713082976426335928320000 : Int) = (3748970477990595076202272781217 : Int) * 2215184713082976426335928320000 * 6922452228384301332299776 := rfl
  have hBridge77 : ((q11EdgeS002G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F01AtanValue.hi)) = N3.frac (3748970477990595076202272781217) (2215184713082976426335928320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8860738852331905705343713280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1860809443287 : Int) * 8860738852331905705343713280000 ≤ (14995881911927908650108113425999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1305152935388461862451857588224 rfl
  have hInt80 : (14995881911927908650108113425999 : Int) * 1099511627776 < ((1860809443287 : Int)+1) * 8860738852331905705343713280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7555585916943443842891855691775 rfl
  have hBridge81 : (rdn ((q11EdgeS002G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F01AtanValue.lo))) = N3.frac (1860809443287) 1099511627776 := root129_rdn_cert (1860809443287 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2215184713082976426335928320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1860809443292 : Int)-1) * 2215184713082976426335928320000 < (3748970477990595076202272781217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 941045674616257815801487163391 rfl
  have hInt84 : (3748970477990595076202272781217 : Int) * 1099511627776 ≤ (1860809443292 : Int) * 2215184713082976426335928320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1274139038466718610534441156608 rfl
  have hBridge85 : (rup ((q11EdgeS002G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F01AtanValue.hi))) = N3.frac (1860809443292) 1099511627776 := root129_rup_cert (1860809443292 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G031082F01.g.lo = N3.frac (1860809443287) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1860809443287 : Int) * 1099511627776 = (1860809443287 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F01AtanValue.lo))) = q11EdgeS002G031082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G031082F01.g.hi = N3.frac (465202360823) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1860809443292 : Int) * 274877906944 = (465202360823 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F01AtanValue.hi))) = q11EdgeS002G031082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G031082F01.l.lo = N3.frac (1494329570547) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1494329570547 : Int) * 1099511627776 = (1494329570547 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F01LogValue.lo) = q11EdgeS002G031082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G031082F01.l.hi = N3.frac (373582392637) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (373582392637 : Int) * 274877906944 = (373582392637 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F01LogValue.hi) = q11EdgeS002G031082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G031082F01.a.lo = N3.frac (418009579223) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (418009579223 : Int) * 274877906944 = (418009579223 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G031082F01AtanValue.lo = q11EdgeS002G031082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G031082F01.a.hi = N3.frac (836019158447) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (836019158447 : Int) * 549755813888 = (836019158447 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G031082F01AtanValue.hi = q11EdgeS002G031082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G031082F01_exact : edge (q11EdgeS002G031082X + frequencyEdge 1) q11EdgeS002G031082Y = q11EdgeS002G031082F01 := by
  rw [q11EdgeS002G031082F01U_exact]
  exact q11EdgeS002G031082F01AtU_exact

end Li2Lean.P0.Q11Data
end
