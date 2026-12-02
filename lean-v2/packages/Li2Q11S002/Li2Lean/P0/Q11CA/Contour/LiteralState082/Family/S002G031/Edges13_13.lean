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
def q11EdgeS002G031082F04U : Rat := ((55506946664945913869 : Rat) / 8058795039989405000)
def q11EdgeS002G031082F04LogArgument : Rat := ((3083487744618817820331536519079566549161 : Rat) / 64944177496557835733102512254025000000)
def q11EdgeS002G031082F04AtanArgument : Rat := ((55506946664945913869 : Rat) / 1570546578000000000)
theorem q11EdgeS002G031082F04U_exact : q11EdgeS002G031082X + frequencyEdge 4 = q11EdgeS002G031082F04U := by
  have hBridge1 : q11EdgeS002G031082X = N3.frac (19242368984993591369) (8058795039989405000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19242368984993591369 : Int) * 2 + (9 : Int) * 8058795039989405000) * (8058795039989405000 : Int) = (55506946664945913869 : Int) * 8058795039989405000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G031082X + frequencyEdge 4) = N3.frac (55506946664945913869) (8058795039989405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G031082F04U = N3.frac (55506946664945913869) (8058795039989405000) := rfl
  have hInt9 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (55506946664945913869 : Int) * 8058795039989405000 = (55506946664945913869 : Int) * 8058795039989405000 := rfl
  have hBridge12 : (q11EdgeS002G031082X + frequencyEdge 4) = q11EdgeS002G031082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G031082F04LogArgument_exact : q11EdgeS002G031082F04U ^ 2 + q11EdgeS002G031082Y ^ 2 = q11EdgeS002G031082F04LogArgument := by
  have hBridge1 : q11EdgeS002G031082F04U = N3.frac (55506946664945913869) (8058795039989405000) := rfl
  have hInt2 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55506946664945913869 : Int) * (55506946664945913869 : Int) * (64944177496557835733102512254025000000 : Int) = (3081021128065150310247536519079566549161 : Int) * 8058795039989405000 * 8058795039989405000 := rfl
  have hBridge6 : (q11EdgeS002G031082F04U * q11EdgeS002G031082F04U) = N3.frac (3081021128065150310247536519079566549161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F04U ^ 2) = (q11EdgeS002G031082F04U * q11EdgeS002G031082F04U) := pow_two q11EdgeS002G031082F04U
  have hBridge8 : (q11EdgeS002G031082F04U ^ 2) = N3.frac (3081021128065150310247536519079566549161) (64944177496557835733102512254025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3081021128065150310247536519079566549161 : Int) * 2597767099862313429324100490161 + (98664662146700403360000000000 : Int) * 64944177496557835733102512254025000000) * (64944177496557835733102512254025000000 : Int) = (3083487744618817820331536519079566549161 : Int) * 64944177496557835733102512254025000000 * 2597767099862313429324100490161 := rfl
  have hBridge21 : ((q11EdgeS002G031082F04U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = N3.frac (3083487744618817820331536519079566549161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G031082F04LogArgument = N3.frac (3083487744618817820331536519079566549161) (64944177496557835733102512254025000000) := rfl
  have hInt23 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3083487744618817820331536519079566549161 : Int) * 64944177496557835733102512254025000000 = (3083487744618817820331536519079566549161 : Int) * 64944177496557835733102512254025000000 := rfl
  have hBridge26 : ((q11EdgeS002G031082F04U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = q11EdgeS002G031082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G031082F04AtanArgument_exact : q11EdgeS002G031082F04U / q11EdgeS002G031082Y = q11EdgeS002G031082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G031082F04U = N3.frac (55506946664945913869) (8058795039989405000) := rfl
  have hBridge2 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (314109315600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55506946664945913869 : Int) * 1611759007997881 * (1570546578000000000 : Int) = (55506946664945913869 : Int) * 8058795039989405000 * (314109315600000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G031082F04U / q11EdgeS002G031082Y) = N3.frac (55506946664945913869) (1570546578000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G031082F04AtanArgument = N3.frac (55506946664945913869) (1570546578000000000) := rfl
  have hInt10 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55506946664945913869 : Int) * 1570546578000000000 = (55506946664945913869 : Int) * 1570546578000000000 := rfl
  have hBridge13 : (q11EdgeS002G031082F04U / q11EdgeS002G031082Y) = q11EdgeS002G031082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G031082F04LogK : Int := 6
def q11EdgeS002G031082F04LogDown : Rat := ((815683839953 : Rat) / 1099511627776)
def q11EdgeS002G031082F04LogUp : Rat := ((407841919977 : Rat) / 549755813888)
def q11EdgeS002G031082F04LogY : Rat := ((-283827787823 : Rat) / 1915195467729)
theorem q11EdgeS002G031082F04LogK_exact : logRed q11EdgeS002G031082F04LogArgument = q11EdgeS002G031082F04LogK := by
  have hBridge1 : q11EdgeS002G031082F04LogArgument = N3.frac (3083487744618817820331536519079566549161) (64944177496557835733102512254025000000) := rfl
  have hInt2 : (64944177496557835733102512254025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4229112380666044246620291393747379559 : Int) * 3083487744618817820331536519079566549161 + (200794231277940610221144702696958995204 : Int) * 64944177496557835733102512254025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G031082F04LogArgument.num = (3083487744618817820331536519079566549161 : Int) ∧ q11EdgeS002G031082F04LogArgument.den = (64944177496557835733102512254025000000 : Nat) := N3.canonical hInt2 (-4229112380666044246620291393747379559) (200794231277940610221144702696958995204) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3083487744618817820331536519079566549161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3083487744618817820331536519079566549161 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3083487744618817820331536519079566549161 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64944177496557835733102512254025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64944177496557835733102512254025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64944177496557835733102512254025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4156427359779701486918560784257600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3083487744618817820331536519079566549161 : Int) * 1 * (4156427359779701486918560784257600000000 : Int) = (3083487744618817820331536519079566549161 : Int) * 64944177496557835733102512254025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS002G031082F04LogArgument / pow2z (6 : Int)) = N3.frac (3083487744618817820331536519079566549161) (4156427359779701486918560784257600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4156427359779701486918560784257600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4156427359779701486918560784257599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3083487744618817820331536519079566549161 : Int) * 3 ≤ (4 : Int) * 4156427359779701486918560784257600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7375246205262352486679633579791700352517 rfl
  have hBridge42 : (q11EdgeS002G031082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (4156427359779701486918560784257600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4156427359779701486918560784257599999999 rfl
  have hInt45 : (2 : Int) * 4156427359779701486918560784257600000000 ≤ (3083487744618817820331536519079566549161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 937608514297050487157487988723499647483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G031082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 125 = 6 := rfl
  have he : (Nat.log2 q11EdgeS002G031082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G031082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3083487744618817820331536519079566549161 : Int) - (Nat.log2 64944177496557835733102512254025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G031082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS002G031082F04LogDown_exact : rdn (q11EdgeS002G031082F04LogArgument / pow2z q11EdgeS002G031082F04LogK) = q11EdgeS002G031082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G031082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G031082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F04LogArgument = N3.frac (3083487744618817820331536519079566549161) (64944177496557835733102512254025000000) := rfl
  have hInt10 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4156427359779701486918560784257600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3083487744618817820331536519079566549161 : Int) * 1 * (4156427359779701486918560784257600000000 : Int) = (3083487744618817820331536519079566549161 : Int) * 64944177496557835733102512254025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F04LogArgument / pow2z q11EdgeS002G031082F04LogK) = N3.frac (3083487744618817820331536519079566549161) (4156427359779701486918560784257600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4156427359779701486918560784257600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (815683839953 : Int) * 4156427359779701486918560784257600000000 ≤ (3083487744618817820331536519079566549161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2366989279728568188884737404637437095936 rfl
  have hInt18 : (3083487744618817820331536519079566549161 : Int) * 1099511627776 < ((815683839953 : Int)+1) * 4156427359779701486918560784257600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1789438080051133298033823379620162904063 rfl
  have hBridge19 : (rdn (q11EdgeS002G031082F04LogArgument / pow2z q11EdgeS002G031082F04LogK)) = N3.frac (815683839953) 1099511627776 := root129_rdn_cert (815683839953 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082F04LogDown = N3.frac (815683839953) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815683839953 : Int) * 1099511627776 = (815683839953 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G031082F04LogArgument / pow2z q11EdgeS002G031082F04LogK)) = q11EdgeS002G031082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082F04LogUp_exact : rup (q11EdgeS002G031082F04LogArgument / pow2z q11EdgeS002G031082F04LogK) = q11EdgeS002G031082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G031082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G031082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F04LogArgument = N3.frac (3083487744618817820331536519079566549161) (64944177496557835733102512254025000000) := rfl
  have hInt10 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4156427359779701486918560784257600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3083487744618817820331536519079566549161 : Int) * 1 * (4156427359779701486918560784257600000000 : Int) = (3083487744618817820331536519079566549161 : Int) * 64944177496557835733102512254025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F04LogArgument / pow2z q11EdgeS002G031082F04LogK) = N3.frac (3083487744618817820331536519079566549161) (4156427359779701486918560784257600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4156427359779701486918560784257600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((815683839954 : Int)-1) * 4156427359779701486918560784257600000000 < (3083487744618817820331536519079566549161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2366989279728568188884737404637437095935 rfl
  have hInt18 : (3083487744618817820331536519079566549161 : Int) * 1099511627776 ≤ (815683839954 : Int) * 4156427359779701486918560784257600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1789438080051133298033823379620162904064 rfl
  have hBridge19 : (rup (q11EdgeS002G031082F04LogArgument / pow2z q11EdgeS002G031082F04LogK)) = N3.frac (815683839954) 1099511627776 := root129_rup_cert (815683839954 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082F04LogUp = N3.frac (407841919977) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815683839954 : Int) * 549755813888 = (407841919977 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G031082F04LogArgument / pow2z q11EdgeS002G031082F04LogK)) = q11EdgeS002G031082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082F04LogY_exact : logCoordinate q11EdgeS002G031082F04LogDown = q11EdgeS002G031082F04LogY := by
  have hBridge1 : q11EdgeS002G031082F04LogDown = N3.frac (815683839953) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((815683839953 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-283827787823 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G031082F04LogDown - (1 : Rat)) = N3.frac (-283827787823) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((815683839953 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1915195467729 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G031082F04LogDown + (1 : Rat)) = N3.frac (1915195467729) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-283827787823 : Int) * 1099511627776 * (1915195467729 : Int) = (-283827787823 : Int) * 1099511627776 * (1915195467729 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G031082F04LogDown - (1 : Rat)) / (q11EdgeS002G031082F04LogDown + (1 : Rat))) = N3.frac (-283827787823) (1915195467729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G031082F04LogDown = ((q11EdgeS002G031082F04LogDown - (1 : Rat)) / (q11EdgeS002G031082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G031082F04LogDown = N3.frac (-283827787823) (1915195467729) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G031082F04LogY = N3.frac (-283827787823) (1915195467729) := rfl
  have hInt23 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-283827787823 : Int) * 1915195467729 = (-283827787823 : Int) * 1915195467729 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G031082F04LogDown = q11EdgeS002G031082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G031082F04LogH0 : Rat := ((28612733959490082513823988582753781857191210309539505134145855928365163917476694781062445710624938340965614347053969075924268 : Rat) / 28402022897541073581015135295956700684172812614819701984191412744266244353197831388394175313817944329192037739229171598370265)
def q11EdgeS002G031082F04LogH1 : Rat := ((2615637235914324160643057271135749138365821715042561275017242974433087214517994081636714544029800307 : Rat) / 7743246102181201769764638887063596737349991465553465402616274661725989305465786926585812473708292665)
def q11EdgeS002G031082F04LogH2 : Rat := ((428946975197394441436631792926794634441050465363708402906938494992628264288 : Rat) / 2111041893573547920860797178608090286861973054441947395175968153360874599065)
def q11EdgeS002G031082F04LogH3 : Rat := ((16729756582193247846122055726510472113303563360255 : Rat) / 115106708933537216137332053102809708731092545345893)
def q11EdgeS002G031082F04LogH4 : Rat := ((507070794987298951213652 : Rat) / 4483078941745192653843539)
def q11EdgeS002G031082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082F04LogP1 : Rat := ((80558213140497907079329 : Rat) / 3667973679609703080417441)
def q11EdgeS002G031082F04LogP2 : Rat := ((6489625704389889668841248851825765935099090241 : Rat) / 13454030914309544743324525687341394527010816988481)
def q11EdgeS002G031082F04LogP3 : Rat := ((522792650696294596184008516128049627575037360460505535330101316728289 : Rat) / 49349031278342678669473180798630682030539629844097471575542112675968497121)
def q11EdgeS002G031082F04LogP4 : Rat := ((42115241783077971649424446842407094579608461409279466500207049828343201098027299545861438081 : Rat) / 181010947843196924488004545411876287366623177116834256165055771313075074673226187894213798086687361)
def q11EdgeS002G031082F04LogP5 : Rat := ((3392728624024798362404658966097073106823391464758361552249839120665721396678571164415884212376499461064238488527649 : Rat) / 663943392410051070725029136788598197811831983203577448981097960255574543321507746741682020323016880422671012085876738663201)
def q11EdgeS002G031082F04LogP6 : Rat := ((273312155622057894724261564213353095092672444456574715388560049446511487190971618880419833992062261073987479791377230464980171187052867521 : Rat) / 2435326888110844034040388274698061003684911627139584622395131079300838399955395549502851659103306002742208138338641472530979395905928204023385288641)
theorem q11EdgeS002G031082F04LogH6_exact : hsum (q11EdgeS002G031082F04LogY ^ 2) 6 0 = q11EdgeS002G031082F04LogH6 := by
  have hBridge1 : q11EdgeS002G031082F04LogY = N3.frac (-283827787823) (1915195467729) := rfl
  have hInt2 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283827787823 : Int) * (-283827787823 : Int) * (3667973679609703080417441 : Int) = (80558213140497907079329 : Int) * 1915195467729 * 1915195467729 := rfl
  have hBridge6 : (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) = N3.frac (80558213140497907079329) (3667973679609703080417441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F04LogY ^ 2) = (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) := pow_two q11EdgeS002G031082F04LogY
  have hBridge8 : (q11EdgeS002G031082F04LogY ^ 2) = N3.frac (80558213140497907079329) (3667973679609703080417441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G031082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G031082F04LogH5_exact : hsum (q11EdgeS002G031082F04LogY ^ 2) 5 1 = q11EdgeS002G031082F04LogH5 := by
  have hBridge1 : q11EdgeS002G031082F04LogY = N3.frac (-283827787823) (1915195467729) := rfl
  have hInt2 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283827787823 : Int) * (-283827787823 : Int) * (3667973679609703080417441 : Int) = (80558213140497907079329 : Int) * 1915195467729 * 1915195467729 := rfl
  have hBridge6 : (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) = N3.frac (80558213140497907079329) (3667973679609703080417441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F04LogY ^ 2) = (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) := pow_two q11EdgeS002G031082F04LogY
  have hBridge8 : (q11EdgeS002G031082F04LogY ^ 2) = N3.frac (80558213140497907079329) (3667973679609703080417441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80558213140497907079329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3667973679609703080417441 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G031082F04LogY ^ 2) * q11EdgeS002G031082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082F04LogY ^ 2) * q11EdgeS002G031082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082F04LogY ^ 2) * q11EdgeS002G031082F04LogH6)) = q11EdgeS002G031082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F04LogY ^ 2) 5 0 q11EdgeS002G031082F04LogH6 q11EdgeS002G031082F04LogH5 q11EdgeS002G031082F04LogH6_exact hBridge32
theorem q11EdgeS002G031082F04LogH4_exact : hsum (q11EdgeS002G031082F04LogY ^ 2) 4 2 = q11EdgeS002G031082F04LogH4 := by
  have hBridge1 : q11EdgeS002G031082F04LogY = N3.frac (-283827787823) (1915195467729) := rfl
  have hInt2 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283827787823 : Int) * (-283827787823 : Int) * (3667973679609703080417441 : Int) = (80558213140497907079329 : Int) * 1915195467729 * 1915195467729 := rfl
  have hBridge6 : (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) = N3.frac (80558213140497907079329) (3667973679609703080417441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F04LogY ^ 2) = (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) := pow_two q11EdgeS002G031082F04LogY
  have hBridge8 : (q11EdgeS002G031082F04LogY ^ 2) = N3.frac (80558213140497907079329) (3667973679609703080417441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F04LogH4 = N3.frac (507070794987298951213652) (4483078941745192653843539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40347710475706733884591851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80558213140497907079329 : Int) * (1 : Int) * (40347710475706733884591851 : Int) = (80558213140497907079329 : Int) * 3667973679609703080417441 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G031082F04LogY ^ 2) * q11EdgeS002G031082F04LogH5) = N3.frac (80558213140497907079329) (40347710475706733884591851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40347710475706733884591851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4483078941745192653843539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40347710475706733884591851 + (80558213140497907079329 : Int) * 9) * (4483078941745192653843539 : Int) = (507070794987298951213652 : Int) * 9 * 40347710475706733884591851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082F04LogY ^ 2) * q11EdgeS002G031082F04LogH5)) = N3.frac (507070794987298951213652) (4483078941745192653843539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4483078941745192653843539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4483078941745192653843539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (507070794987298951213652 : Int) * 4483078941745192653843539 = (507070794987298951213652 : Int) * 4483078941745192653843539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082F04LogY ^ 2) * q11EdgeS002G031082F04LogH5)) = q11EdgeS002G031082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F04LogY ^ 2) 4 1 q11EdgeS002G031082F04LogH5 q11EdgeS002G031082F04LogH4 q11EdgeS002G031082F04LogH5_exact hBridge32
theorem q11EdgeS002G031082F04LogH3_exact : hsum (q11EdgeS002G031082F04LogY ^ 2) 3 3 = q11EdgeS002G031082F04LogH3 := by
  have hBridge1 : q11EdgeS002G031082F04LogY = N3.frac (-283827787823) (1915195467729) := rfl
  have hInt2 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283827787823 : Int) * (-283827787823 : Int) * (3667973679609703080417441 : Int) = (80558213140497907079329 : Int) * 1915195467729 * 1915195467729 := rfl
  have hBridge6 : (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) = N3.frac (80558213140497907079329) (3667973679609703080417441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F04LogY ^ 2) = (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) := pow_two q11EdgeS002G031082F04LogY
  have hBridge8 : (q11EdgeS002G031082F04LogY ^ 2) = N3.frac (80558213140497907079329) (3667973679609703080417441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F04LogH3 = N3.frac (16729756582193247846122055726510472113303563360255) (115106708933537216137332053102809708731092545345893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F04LogH4 = N3.frac (507070794987298951213652) (4483078941745192653843539) := rfl
  have hInt19 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4483078941745192653843539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16443815561933888019618864728972815533013220763699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80558213140497907079329 : Int) * (507070794987298951213652 : Int) * (16443815561933888019618864728972815533013220763699 : Int) = (40848717179908546643312999648236654327191799508 : Int) * 3667973679609703080417441 * 4483078941745192653843539 := rfl
  have hBridge23 : ((q11EdgeS002G031082F04LogY ^ 2) * q11EdgeS002G031082F04LogH4) = N3.frac (40848717179908546643312999648236654327191799508) (16443815561933888019618864728972815533013220763699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16443815561933888019618864728972815533013220763699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (115106708933537216137332053102809708731092545345893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16443815561933888019618864728972815533013220763699 + (40848717179908546643312999648236654327191799508 : Int) * 7) * (115106708933537216137332053102809708731092545345893 : Int) = (16729756582193247846122055726510472113303563360255 : Int) * 7 * 16443815561933888019618864728972815533013220763699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082F04LogY ^ 2) * q11EdgeS002G031082F04LogH4)) = N3.frac (16729756582193247846122055726510472113303563360255) (115106708933537216137332053102809708731092545345893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115106708933537216137332053102809708731092545345893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (115106708933537216137332053102809708731092545345893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16729756582193247846122055726510472113303563360255 : Int) * 115106708933537216137332053102809708731092545345893 = (16729756582193247846122055726510472113303563360255 : Int) * 115106708933537216137332053102809708731092545345893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082F04LogY ^ 2) * q11EdgeS002G031082F04LogH4)) = q11EdgeS002G031082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F04LogY ^ 2) 3 2 q11EdgeS002G031082F04LogH4 q11EdgeS002G031082F04LogH3 q11EdgeS002G031082F04LogH4_exact hBridge32
theorem q11EdgeS002G031082F04LogH2_exact : hsum (q11EdgeS002G031082F04LogY ^ 2) 2 4 = q11EdgeS002G031082F04LogH2 := by
  have hBridge1 : q11EdgeS002G031082F04LogY = N3.frac (-283827787823) (1915195467729) := rfl
  have hInt2 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283827787823 : Int) * (-283827787823 : Int) * (3667973679609703080417441 : Int) = (80558213140497907079329 : Int) * 1915195467729 * 1915195467729 := rfl
  have hBridge6 : (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) = N3.frac (80558213140497907079329) (3667973679609703080417441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F04LogY ^ 2) = (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) := pow_two q11EdgeS002G031082F04LogY
  have hBridge8 : (q11EdgeS002G031082F04LogY ^ 2) = N3.frac (80558213140497907079329) (3667973679609703080417441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F04LogH2 = N3.frac (428946975197394441436631792926794634441050465363708402906938494992628264288) (2111041893573547920860797178608090286861973054441947395175968153360874599065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F04LogH3 = N3.frac (16729756582193247846122055726510472113303563360255) (115106708933537216137332053102809708731092545345893) := rfl
  have hInt19 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (115106708933537216137332053102809708731092545345893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (422208378714709584172159435721618057372394610888389479035193630672174919813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80558213140497907079329 : Int) * (16729756582193247846122055726510472113303563360255 : Int) * (422208378714709584172159435721618057372394610888389479035193630672174919813 : Int) = (1347719296536971452894471441035315413731170895063784774348972864090668895 : Int) * 3667973679609703080417441 * 115106708933537216137332053102809708731092545345893 := rfl
  have hBridge23 : ((q11EdgeS002G031082F04LogY ^ 2) * q11EdgeS002G031082F04LogH3) = N3.frac (1347719296536971452894471441035315413731170895063784774348972864090668895) (422208378714709584172159435721618057372394610888389479035193630672174919813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (422208378714709584172159435721618057372394610888389479035193630672174919813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2111041893573547920860797178608090286861973054441947395175968153360874599065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 422208378714709584172159435721618057372394610888389479035193630672174919813 + (1347719296536971452894471441035315413731170895063784774348972864090668895 : Int) * 5) * (2111041893573547920860797178608090286861973054441947395175968153360874599065 : Int) = (428946975197394441436631792926794634441050465363708402906938494992628264288 : Int) * 5 * 422208378714709584172159435721618057372394610888389479035193630672174919813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082F04LogY ^ 2) * q11EdgeS002G031082F04LogH3)) = N3.frac (428946975197394441436631792926794634441050465363708402906938494992628264288) (2111041893573547920860797178608090286861973054441947395175968153360874599065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2111041893573547920860797178608090286861973054441947395175968153360874599065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2111041893573547920860797178608090286861973054441947395175968153360874599065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (428946975197394441436631792926794634441050465363708402906938494992628264288 : Int) * 2111041893573547920860797178608090286861973054441947395175968153360874599065 = (428946975197394441436631792926794634441050465363708402906938494992628264288 : Int) * 2111041893573547920860797178608090286861973054441947395175968153360874599065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082F04LogY ^ 2) * q11EdgeS002G031082F04LogH3)) = q11EdgeS002G031082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F04LogY ^ 2) 2 3 q11EdgeS002G031082F04LogH3 q11EdgeS002G031082F04LogH2 q11EdgeS002G031082F04LogH3_exact hBridge32
theorem q11EdgeS002G031082F04LogH1_exact : hsum (q11EdgeS002G031082F04LogY ^ 2) 1 5 = q11EdgeS002G031082F04LogH1 := by
  have hBridge1 : q11EdgeS002G031082F04LogY = N3.frac (-283827787823) (1915195467729) := rfl
  have hInt2 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283827787823 : Int) * (-283827787823 : Int) * (3667973679609703080417441 : Int) = (80558213140497907079329 : Int) * 1915195467729 * 1915195467729 := rfl
  have hBridge6 : (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) = N3.frac (80558213140497907079329) (3667973679609703080417441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F04LogY ^ 2) = (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) := pow_two q11EdgeS002G031082F04LogY
  have hBridge8 : (q11EdgeS002G031082F04LogY ^ 2) = N3.frac (80558213140497907079329) (3667973679609703080417441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F04LogH1 = N3.frac (2615637235914324160643057271135749138365821715042561275017242974433087214517994081636714544029800307) (7743246102181201769764638887063596737349991465553465402616274661725989305465786926585812473708292665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F04LogH2 = N3.frac (428946975197394441436631792926794634441050465363708402906938494992628264288) (2111041893573547920860797178608090286861973054441947395175968153360874599065) := rfl
  have hInt19 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2111041893573547920860797178608090286861973054441947395175968153360874599065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7743246102181201769764638887063596737349991465553465402616274661725989305465786926585812473708292665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80558213140497907079329 : Int) * (428946975197394441436631792926794634441050465363708402906938494992628264288 : Int) * (7743246102181201769764638887063596737349991465553465402616274661725989305465786926585812473708292665 : Int) = (34555201853923570721510975447883559249157893191406140811818087191090779362731772774777052793702752 : Int) * 3667973679609703080417441 * 2111041893573547920860797178608090286861973054441947395175968153360874599065 := rfl
  have hBridge23 : ((q11EdgeS002G031082F04LogY ^ 2) * q11EdgeS002G031082F04LogH2) = N3.frac (34555201853923570721510975447883559249157893191406140811818087191090779362731772774777052793702752) (7743246102181201769764638887063596737349991465553465402616274661725989305465786926585812473708292665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7743246102181201769764638887063596737349991465553465402616274661725989305465786926585812473708292665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7743246102181201769764638887063596737349991465553465402616274661725989305465786926585812473708292665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7743246102181201769764638887063596737349991465553465402616274661725989305465786926585812473708292665 + (34555201853923570721510975447883559249157893191406140811818087191090779362731772774777052793702752 : Int) * 3) * (7743246102181201769764638887063596737349991465553465402616274661725989305465786926585812473708292665 : Int) = (2615637235914324160643057271135749138365821715042561275017242974433087214517994081636714544029800307 : Int) * 3 * 7743246102181201769764638887063596737349991465553465402616274661725989305465786926585812473708292665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082F04LogY ^ 2) * q11EdgeS002G031082F04LogH2)) = N3.frac (2615637235914324160643057271135749138365821715042561275017242974433087214517994081636714544029800307) (7743246102181201769764638887063596737349991465553465402616274661725989305465786926585812473708292665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7743246102181201769764638887063596737349991465553465402616274661725989305465786926585812473708292665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7743246102181201769764638887063596737349991465553465402616274661725989305465786926585812473708292665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2615637235914324160643057271135749138365821715042561275017242974433087214517994081636714544029800307 : Int) * 7743246102181201769764638887063596737349991465553465402616274661725989305465786926585812473708292665 = (2615637235914324160643057271135749138365821715042561275017242974433087214517994081636714544029800307 : Int) * 7743246102181201769764638887063596737349991465553465402616274661725989305465786926585812473708292665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082F04LogY ^ 2) * q11EdgeS002G031082F04LogH2)) = q11EdgeS002G031082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F04LogY ^ 2) 1 4 q11EdgeS002G031082F04LogH2 q11EdgeS002G031082F04LogH1 q11EdgeS002G031082F04LogH2_exact hBridge32
theorem q11EdgeS002G031082F04LogH0_exact : hsum (q11EdgeS002G031082F04LogY ^ 2) 0 6 = q11EdgeS002G031082F04LogH0 := by
  have hBridge1 : q11EdgeS002G031082F04LogY = N3.frac (-283827787823) (1915195467729) := rfl
  have hInt2 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283827787823 : Int) * (-283827787823 : Int) * (3667973679609703080417441 : Int) = (80558213140497907079329 : Int) * 1915195467729 * 1915195467729 := rfl
  have hBridge6 : (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) = N3.frac (80558213140497907079329) (3667973679609703080417441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F04LogY ^ 2) = (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) := pow_two q11EdgeS002G031082F04LogY
  have hBridge8 : (q11EdgeS002G031082F04LogY ^ 2) = N3.frac (80558213140497907079329) (3667973679609703080417441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082F04LogH0 = N3.frac (28612733959490082513823988582753781857191210309539505134145855928365163917476694781062445710624938340965614347053969075924268) (28402022897541073581015135295956700684172812614819701984191412744266244353197831388394175313817944329192037739229171598370265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082F04LogH1 = N3.frac (2615637235914324160643057271135749138365821715042561275017242974433087214517994081636714544029800307) (7743246102181201769764638887063596737349991465553465402616274661725989305465786926585812473708292665) := rfl
  have hInt19 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7743246102181201769764638887063596737349991465553465402616274661725989305465786926585812473708292665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28402022897541073581015135295956700684172812614819701984191412744266244353197831388394175313817944329192037739229171598370265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80558213140497907079329 : Int) * (2615637235914324160643057271135749138365821715042561275017242974433087214517994081636714544029800307 : Int) * (28402022897541073581015135295956700684172812614819701984191412744266244353197831388394175313817944329192037739229171598370265 : Int) = (210711061949008932808853286797081173018397694719803149954443184098919564278863392668270396806994011773576607824797477554003 : Int) * 3667973679609703080417441 * 7743246102181201769764638887063596737349991465553465402616274661725989305465786926585812473708292665 := rfl
  have hBridge23 : ((q11EdgeS002G031082F04LogY ^ 2) * q11EdgeS002G031082F04LogH1) = N3.frac (210711061949008932808853286797081173018397694719803149954443184098919564278863392668270396806994011773576607824797477554003) (28402022897541073581015135295956700684172812614819701984191412744266244353197831388394175313817944329192037739229171598370265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28402022897541073581015135295956700684172812614819701984191412744266244353197831388394175313817944329192037739229171598370265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28402022897541073581015135295956700684172812614819701984191412744266244353197831388394175313817944329192037739229171598370265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28402022897541073581015135295956700684172812614819701984191412744266244353197831388394175313817944329192037739229171598370265 + (210711061949008932808853286797081173018397694719803149954443184098919564278863392668270396806994011773576607824797477554003 : Int) * 1) * (28402022897541073581015135295956700684172812614819701984191412744266244353197831388394175313817944329192037739229171598370265 : Int) = (28612733959490082513823988582753781857191210309539505134145855928365163917476694781062445710624938340965614347053969075924268 : Int) * 1 * 28402022897541073581015135295956700684172812614819701984191412744266244353197831388394175313817944329192037739229171598370265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082F04LogY ^ 2) * q11EdgeS002G031082F04LogH1)) = N3.frac (28612733959490082513823988582753781857191210309539505134145855928365163917476694781062445710624938340965614347053969075924268) (28402022897541073581015135295956700684172812614819701984191412744266244353197831388394175313817944329192037739229171598370265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28402022897541073581015135295956700684172812614819701984191412744266244353197831388394175313817944329192037739229171598370265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28402022897541073581015135295956700684172812614819701984191412744266244353197831388394175313817944329192037739229171598370265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28612733959490082513823988582753781857191210309539505134145855928365163917476694781062445710624938340965614347053969075924268 : Int) * 28402022897541073581015135295956700684172812614819701984191412744266244353197831388394175313817944329192037739229171598370265 = (28612733959490082513823988582753781857191210309539505134145855928365163917476694781062445710624938340965614347053969075924268 : Int) * 28402022897541073581015135295956700684172812614819701984191412744266244353197831388394175313817944329192037739229171598370265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082F04LogY ^ 2) * q11EdgeS002G031082F04LogH1)) = q11EdgeS002G031082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082F04LogY ^ 2) 0 5 q11EdgeS002G031082F04LogH1 q11EdgeS002G031082F04LogH0 q11EdgeS002G031082F04LogH1_exact hBridge32
theorem q11EdgeS002G031082F04LogP0_exact : (q11EdgeS002G031082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G031082F04LogP0 := by
  have hBridge1 : q11EdgeS002G031082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G031082F04LogP1_exact : (q11EdgeS002G031082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G031082F04LogP1 := by
  have hBridge1 : q11EdgeS002G031082F04LogP1 = N3.frac (80558213140497907079329) (3667973679609703080417441) := rfl
  have hBridge2 : q11EdgeS002G031082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082F04LogY = N3.frac (-283827787823) (1915195467729) := rfl
  have hInt4 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283827787823 : Int) * (-283827787823 : Int) * (3667973679609703080417441 : Int) = (80558213140497907079329 : Int) * 1915195467729 * 1915195467729 := rfl
  have hBridge8 : (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) = N3.frac (80558213140497907079329) (3667973679609703080417441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F04LogY ^ 2) = (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) := pow_two q11EdgeS002G031082F04LogY
  have hBridge10 : (q11EdgeS002G031082F04LogY ^ 2) = N3.frac (80558213140497907079329) (3667973679609703080417441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80558213140497907079329 : Int) * (3667973679609703080417441 : Int) = (80558213140497907079329 : Int) * 1 * 3667973679609703080417441 := rfl
  have hBridge15 : (q11EdgeS002G031082F04LogP0 * (q11EdgeS002G031082F04LogY ^ 2)) = N3.frac (80558213140497907079329) (3667973679609703080417441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80558213140497907079329 : Int) * 3667973679609703080417441 = (80558213140497907079329 : Int) * 3667973679609703080417441 := rfl
  have hBridge19 : (q11EdgeS002G031082F04LogP0 * (q11EdgeS002G031082F04LogY ^ 2)) = q11EdgeS002G031082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F04LogY ^ 2) 0 q11EdgeS002G031082F04LogP0 q11EdgeS002G031082F04LogP1 q11EdgeS002G031082F04LogP0_exact hBridge19
theorem q11EdgeS002G031082F04LogP2_exact : (q11EdgeS002G031082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G031082F04LogP2 := by
  have hBridge1 : q11EdgeS002G031082F04LogP2 = N3.frac (6489625704389889668841248851825765935099090241) (13454030914309544743324525687341394527010816988481) := rfl
  have hBridge2 : q11EdgeS002G031082F04LogP1 = N3.frac (80558213140497907079329) (3667973679609703080417441) := rfl
  have hBridge3 : q11EdgeS002G031082F04LogY = N3.frac (-283827787823) (1915195467729) := rfl
  have hInt4 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283827787823 : Int) * (-283827787823 : Int) * (3667973679609703080417441 : Int) = (80558213140497907079329 : Int) * 1915195467729 * 1915195467729 := rfl
  have hBridge8 : (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) = N3.frac (80558213140497907079329) (3667973679609703080417441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F04LogY ^ 2) = (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) := pow_two q11EdgeS002G031082F04LogY
  have hBridge10 : (q11EdgeS002G031082F04LogY ^ 2) = N3.frac (80558213140497907079329) (3667973679609703080417441) := hBridge9.trans hBridge8
  have hInt11 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13454030914309544743324525687341394527010816988481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80558213140497907079329 : Int) * (80558213140497907079329 : Int) * (13454030914309544743324525687341394527010816988481 : Int) = (6489625704389889668841248851825765935099090241 : Int) * 3667973679609703080417441 * 3667973679609703080417441 := rfl
  have hBridge15 : (q11EdgeS002G031082F04LogP1 * (q11EdgeS002G031082F04LogY ^ 2)) = N3.frac (6489625704389889668841248851825765935099090241) (13454030914309544743324525687341394527010816988481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13454030914309544743324525687341394527010816988481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13454030914309544743324525687341394527010816988481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6489625704389889668841248851825765935099090241 : Int) * 13454030914309544743324525687341394527010816988481 = (6489625704389889668841248851825765935099090241 : Int) * 13454030914309544743324525687341394527010816988481 := rfl
  have hBridge19 : (q11EdgeS002G031082F04LogP1 * (q11EdgeS002G031082F04LogY ^ 2)) = q11EdgeS002G031082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F04LogY ^ 2) 1 q11EdgeS002G031082F04LogP1 q11EdgeS002G031082F04LogP2 q11EdgeS002G031082F04LogP1_exact hBridge19
theorem q11EdgeS002G031082F04LogP3_exact : (q11EdgeS002G031082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G031082F04LogP3 := by
  have hBridge1 : q11EdgeS002G031082F04LogP3 = N3.frac (522792650696294596184008516128049627575037360460505535330101316728289) (49349031278342678669473180798630682030539629844097471575542112675968497121) := rfl
  have hBridge2 : q11EdgeS002G031082F04LogP2 = N3.frac (6489625704389889668841248851825765935099090241) (13454030914309544743324525687341394527010816988481) := rfl
  have hBridge3 : q11EdgeS002G031082F04LogY = N3.frac (-283827787823) (1915195467729) := rfl
  have hInt4 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283827787823 : Int) * (-283827787823 : Int) * (3667973679609703080417441 : Int) = (80558213140497907079329 : Int) * 1915195467729 * 1915195467729 := rfl
  have hBridge8 : (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) = N3.frac (80558213140497907079329) (3667973679609703080417441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F04LogY ^ 2) = (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) := pow_two q11EdgeS002G031082F04LogY
  have hBridge10 : (q11EdgeS002G031082F04LogY ^ 2) = N3.frac (80558213140497907079329) (3667973679609703080417441) := hBridge9.trans hBridge8
  have hInt11 : (13454030914309544743324525687341394527010816988481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49349031278342678669473180798630682030539629844097471575542112675968497121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6489625704389889668841248851825765935099090241 : Int) * (80558213140497907079329 : Int) * (49349031278342678669473180798630682030539629844097471575542112675968497121 : Int) = (522792650696294596184008516128049627575037360460505535330101316728289 : Int) * 13454030914309544743324525687341394527010816988481 * 3667973679609703080417441 := rfl
  have hBridge15 : (q11EdgeS002G031082F04LogP2 * (q11EdgeS002G031082F04LogY ^ 2)) = N3.frac (522792650696294596184008516128049627575037360460505535330101316728289) (49349031278342678669473180798630682030539629844097471575542112675968497121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49349031278342678669473180798630682030539629844097471575542112675968497121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49349031278342678669473180798630682030539629844097471575542112675968497121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (522792650696294596184008516128049627575037360460505535330101316728289 : Int) * 49349031278342678669473180798630682030539629844097471575542112675968497121 = (522792650696294596184008516128049627575037360460505535330101316728289 : Int) * 49349031278342678669473180798630682030539629844097471575542112675968497121 := rfl
  have hBridge19 : (q11EdgeS002G031082F04LogP2 * (q11EdgeS002G031082F04LogY ^ 2)) = q11EdgeS002G031082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F04LogY ^ 2) 2 q11EdgeS002G031082F04LogP2 q11EdgeS002G031082F04LogP3 q11EdgeS002G031082F04LogP2_exact hBridge19
theorem q11EdgeS002G031082F04LogP4_exact : (q11EdgeS002G031082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G031082F04LogP4 := by
  have hBridge1 : q11EdgeS002G031082F04LogP4 = N3.frac (42115241783077971649424446842407094579608461409279466500207049828343201098027299545861438081) (181010947843196924488004545411876287366623177116834256165055771313075074673226187894213798086687361) := rfl
  have hBridge2 : q11EdgeS002G031082F04LogP3 = N3.frac (522792650696294596184008516128049627575037360460505535330101316728289) (49349031278342678669473180798630682030539629844097471575542112675968497121) := rfl
  have hBridge3 : q11EdgeS002G031082F04LogY = N3.frac (-283827787823) (1915195467729) := rfl
  have hInt4 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283827787823 : Int) * (-283827787823 : Int) * (3667973679609703080417441 : Int) = (80558213140497907079329 : Int) * 1915195467729 * 1915195467729 := rfl
  have hBridge8 : (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) = N3.frac (80558213140497907079329) (3667973679609703080417441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F04LogY ^ 2) = (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) := pow_two q11EdgeS002G031082F04LogY
  have hBridge10 : (q11EdgeS002G031082F04LogY ^ 2) = N3.frac (80558213140497907079329) (3667973679609703080417441) := hBridge9.trans hBridge8
  have hInt11 : (49349031278342678669473180798630682030539629844097471575542112675968497121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181010947843196924488004545411876287366623177116834256165055771313075074673226187894213798086687361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (522792650696294596184008516128049627575037360460505535330101316728289 : Int) * (80558213140497907079329 : Int) * (181010947843196924488004545411876287366623177116834256165055771313075074673226187894213798086687361 : Int) = (42115241783077971649424446842407094579608461409279466500207049828343201098027299545861438081 : Int) * 49349031278342678669473180798630682030539629844097471575542112675968497121 * 3667973679609703080417441 := rfl
  have hBridge15 : (q11EdgeS002G031082F04LogP3 * (q11EdgeS002G031082F04LogY ^ 2)) = N3.frac (42115241783077971649424446842407094579608461409279466500207049828343201098027299545861438081) (181010947843196924488004545411876287366623177116834256165055771313075074673226187894213798086687361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181010947843196924488004545411876287366623177116834256165055771313075074673226187894213798086687361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181010947843196924488004545411876287366623177116834256165055771313075074673226187894213798086687361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42115241783077971649424446842407094579608461409279466500207049828343201098027299545861438081 : Int) * 181010947843196924488004545411876287366623177116834256165055771313075074673226187894213798086687361 = (42115241783077971649424446842407094579608461409279466500207049828343201098027299545861438081 : Int) * 181010947843196924488004545411876287366623177116834256165055771313075074673226187894213798086687361 := rfl
  have hBridge19 : (q11EdgeS002G031082F04LogP3 * (q11EdgeS002G031082F04LogY ^ 2)) = q11EdgeS002G031082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F04LogY ^ 2) 3 q11EdgeS002G031082F04LogP3 q11EdgeS002G031082F04LogP4 q11EdgeS002G031082F04LogP3_exact hBridge19
theorem q11EdgeS002G031082F04LogP5_exact : (q11EdgeS002G031082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G031082F04LogP5 := by
  have hBridge1 : q11EdgeS002G031082F04LogP5 = N3.frac (3392728624024798362404658966097073106823391464758361552249839120665721396678571164415884212376499461064238488527649) (663943392410051070725029136788598197811831983203577448981097960255574543321507746741682020323016880422671012085876738663201) := rfl
  have hBridge2 : q11EdgeS002G031082F04LogP4 = N3.frac (42115241783077971649424446842407094579608461409279466500207049828343201098027299545861438081) (181010947843196924488004545411876287366623177116834256165055771313075074673226187894213798086687361) := rfl
  have hBridge3 : q11EdgeS002G031082F04LogY = N3.frac (-283827787823) (1915195467729) := rfl
  have hInt4 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283827787823 : Int) * (-283827787823 : Int) * (3667973679609703080417441 : Int) = (80558213140497907079329 : Int) * 1915195467729 * 1915195467729 := rfl
  have hBridge8 : (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) = N3.frac (80558213140497907079329) (3667973679609703080417441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F04LogY ^ 2) = (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) := pow_two q11EdgeS002G031082F04LogY
  have hBridge10 : (q11EdgeS002G031082F04LogY ^ 2) = N3.frac (80558213140497907079329) (3667973679609703080417441) := hBridge9.trans hBridge8
  have hInt11 : (181010947843196924488004545411876287366623177116834256165055771313075074673226187894213798086687361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (663943392410051070725029136788598197811831983203577448981097960255574543321507746741682020323016880422671012085876738663201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42115241783077971649424446842407094579608461409279466500207049828343201098027299545861438081 : Int) * (80558213140497907079329 : Int) * (663943392410051070725029136788598197811831983203577448981097960255574543321507746741682020323016880422671012085876738663201 : Int) = (3392728624024798362404658966097073106823391464758361552249839120665721396678571164415884212376499461064238488527649 : Int) * 181010947843196924488004545411876287366623177116834256165055771313075074673226187894213798086687361 * 3667973679609703080417441 := rfl
  have hBridge15 : (q11EdgeS002G031082F04LogP4 * (q11EdgeS002G031082F04LogY ^ 2)) = N3.frac (3392728624024798362404658966097073106823391464758361552249839120665721396678571164415884212376499461064238488527649) (663943392410051070725029136788598197811831983203577448981097960255574543321507746741682020323016880422671012085876738663201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (663943392410051070725029136788598197811831983203577448981097960255574543321507746741682020323016880422671012085876738663201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (663943392410051070725029136788598197811831983203577448981097960255574543321507746741682020323016880422671012085876738663201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3392728624024798362404658966097073106823391464758361552249839120665721396678571164415884212376499461064238488527649 : Int) * 663943392410051070725029136788598197811831983203577448981097960255574543321507746741682020323016880422671012085876738663201 = (3392728624024798362404658966097073106823391464758361552249839120665721396678571164415884212376499461064238488527649 : Int) * 663943392410051070725029136788598197811831983203577448981097960255574543321507746741682020323016880422671012085876738663201 := rfl
  have hBridge19 : (q11EdgeS002G031082F04LogP4 * (q11EdgeS002G031082F04LogY ^ 2)) = q11EdgeS002G031082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F04LogY ^ 2) 4 q11EdgeS002G031082F04LogP4 q11EdgeS002G031082F04LogP5 q11EdgeS002G031082F04LogP4_exact hBridge19
theorem q11EdgeS002G031082F04LogP6_exact : (q11EdgeS002G031082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G031082F04LogP6 := by
  have hBridge1 : q11EdgeS002G031082F04LogP6 = N3.frac (273312155622057894724261564213353095092672444456574715388560049446511487190971618880419833992062261073987479791377230464980171187052867521) (2435326888110844034040388274698061003684911627139584622395131079300838399955395549502851659103306002742208138338641472530979395905928204023385288641) := rfl
  have hBridge2 : q11EdgeS002G031082F04LogP5 = N3.frac (3392728624024798362404658966097073106823391464758361552249839120665721396678571164415884212376499461064238488527649) (663943392410051070725029136788598197811831983203577448981097960255574543321507746741682020323016880422671012085876738663201) := rfl
  have hBridge3 : q11EdgeS002G031082F04LogY = N3.frac (-283827787823) (1915195467729) := rfl
  have hInt4 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283827787823 : Int) * (-283827787823 : Int) * (3667973679609703080417441 : Int) = (80558213140497907079329 : Int) * 1915195467729 * 1915195467729 := rfl
  have hBridge8 : (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) = N3.frac (80558213140497907079329) (3667973679609703080417441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F04LogY ^ 2) = (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) := pow_two q11EdgeS002G031082F04LogY
  have hBridge10 : (q11EdgeS002G031082F04LogY ^ 2) = N3.frac (80558213140497907079329) (3667973679609703080417441) := hBridge9.trans hBridge8
  have hInt11 : (663943392410051070725029136788598197811831983203577448981097960255574543321507746741682020323016880422671012085876738663201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2435326888110844034040388274698061003684911627139584622395131079300838399955395549502851659103306002742208138338641472530979395905928204023385288641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3392728624024798362404658966097073106823391464758361552249839120665721396678571164415884212376499461064238488527649 : Int) * (80558213140497907079329 : Int) * (2435326888110844034040388274698061003684911627139584622395131079300838399955395549502851659103306002742208138338641472530979395905928204023385288641 : Int) = (273312155622057894724261564213353095092672444456574715388560049446511487190971618880419833992062261073987479791377230464980171187052867521 : Int) * 663943392410051070725029136788598197811831983203577448981097960255574543321507746741682020323016880422671012085876738663201 * 3667973679609703080417441 := rfl
  have hBridge15 : (q11EdgeS002G031082F04LogP5 * (q11EdgeS002G031082F04LogY ^ 2)) = N3.frac (273312155622057894724261564213353095092672444456574715388560049446511487190971618880419833992062261073987479791377230464980171187052867521) (2435326888110844034040388274698061003684911627139584622395131079300838399955395549502851659103306002742208138338641472530979395905928204023385288641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2435326888110844034040388274698061003684911627139584622395131079300838399955395549502851659103306002742208138338641472530979395905928204023385288641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2435326888110844034040388274698061003684911627139584622395131079300838399955395549502851659103306002742208138338641472530979395905928204023385288641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (273312155622057894724261564213353095092672444456574715388560049446511487190971618880419833992062261073987479791377230464980171187052867521 : Int) * 2435326888110844034040388274698061003684911627139584622395131079300838399955395549502851659103306002742208138338641472530979395905928204023385288641 = (273312155622057894724261564213353095092672444456574715388560049446511487190971618880419833992062261073987479791377230464980171187052867521 : Int) * 2435326888110844034040388274698061003684911627139584622395131079300838399955395549502851659103306002742208138338641472530979395905928204023385288641 := rfl
  have hBridge19 : (q11EdgeS002G031082F04LogP5 * (q11EdgeS002G031082F04LogY ^ 2)) = q11EdgeS002G031082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F04LogY ^ 2) 5 q11EdgeS002G031082F04LogP5 q11EdgeS002G031082F04LogP6 q11EdgeS002G031082F04LogP5_exact hBridge19
def q11EdgeS002G031082F04LogPositive : QI := ⟨((4244432121703 : Rat) / 1099511627776), ((1061108030445 : Rat) / 274877906944)⟩
theorem q11EdgeS002G031082F04LogPositive_exact : logPos q11EdgeS002G031082F04LogArgument q11EdgeS002G031082F04LogK = q11EdgeS002G031082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G031082F04LogArgument q11EdgeS002G031082F04LogK q11EdgeS002G031082F04LogDown q11EdgeS002G031082F04LogUp q11EdgeS002G031082F04LogY q11EdgeS002G031082F04LogH0 q11EdgeS002G031082F04LogP6 q11EdgeS002G031082F04LogPositive
    q11EdgeS002G031082F04LogDown_exact q11EdgeS002G031082F04LogUp_exact q11EdgeS002G031082F04LogY_exact q11EdgeS002G031082F04LogH0_exact q11EdgeS002G031082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F04LogDown = N3.frac (815683839953) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G031082F04LogUp = N3.frac (407841919977) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G031082F04LogY = N3.frac (-283827787823) (1915195467729) := rfl
  have hBridge7 : q11EdgeS002G031082F04LogH0 = N3.frac (28612733959490082513823988582753781857191210309539505134145855928365163917476694781062445710624938340965614347053969075924268) (28402022897541073581015135295956700684172812614819701984191412744266244353197831388394175313817944329192037739229171598370265) := rfl
  have hBridge8 : q11EdgeS002G031082F04LogP6 = N3.frac (273312155622057894724261564213353095092672444456574715388560049446511487190971618880419833992062261073987479791377230464980171187052867521) (2435326888110844034040388274698061003684911627139584622395131079300838399955395549502851659103306002742208138338641472530979395905928204023385288641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (815683839953 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 815683839952 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G031082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1915195467729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1915195467728 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-283827787823 : Int) * 1 < (0 : Int) * 1915195467729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283827787822 rfl
  have hBridge16 : q11EdgeS002G031082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G031082F04LogY) = N3.frac (283827787823) (1915195467729) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-283827787823) (1915195467729))
  have hInt18 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28402022897541073581015135295956700684172812614819701984191412744266244353197831388394175313817944329192037739229171598370265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54395425527705944260981087017768010209356004163305090658617862094620281316928925762764060052366783246300227866645633031261942210800678185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-283827787823 : Int) * (28612733959490082513823988582753781857191210309539505134145855928365163917476694781062445710624938340965614347053969075924268 : Int) * (54395425527705944260981087017768010209356004163305090658617862094620281316928925762764060052366783246300227866645633031261942210800678185 : Int) = (-8121088983290097817006397495833414874013693726476548816050769148770754431634190807866723279668711456172046017834478620011436515520588564 : Int) * 1915195467729 * 28402022897541073581015135295956700684172812614819701984191412744266244353197831388394175313817944329192037739229171598370265 := rfl
  have hBridge22 : (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogH0) = N3.frac (-8121088983290097817006397495833414874013693726476548816050769148770754431634190807866723279668711456172046017834478620011436515520588564) (54395425527705944260981087017768010209356004163305090658617862094620281316928925762764060052366783246300227866645633031261942210800678185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (54395425527705944260981087017768010209356004163305090658617862094620281316928925762764060052366783246300227866645633031261942210800678185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54395425527705944260981087017768010209356004163305090658617862094620281316928925762764060052366783246300227866645633031261942210800678185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8121088983290097817006397495833414874013693726476548816050769148770754431634190807866723279668711456172046017834478620011436515520588564 : Int) * (54395425527705944260981087017768010209356004163305090658617862094620281316928925762764060052366783246300227866645633031261942210800678185 : Int) = (-16242177966580195634012794991666829748027387452953097632101538297541508863268381615733446559337422912344092035668957240022873031041177128 : Int) * 1 * 54395425527705944260981087017768010209356004163305090658617862094620281316928925762764060052366783246300227866645633031261942210800678185 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogH0)) = N3.frac (-16242177966580195634012794991666829748027387452953097632101538297541508863268381615733446559337422912344092035668957240022873031041177128) (54395425527705944260981087017768010209356004163305090658617862094620281316928925762764060052366783246300227866645633031261942210800678185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2435326888110844034040388274698061003684911627139584622395131079300838399955395549502851659103306002742208138338641472530979395905928204023385288641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4664127018548457988970950619437120280201699516279627221258818915673833789704417752167318956675659800652076672115744791978406389584516034388460327532777665766289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283827787823 : Int) * (273312155622057894724261564213353095092672444456574715388560049446511487190971618880419833992062261073987479791377230464980171187052867521 : Int) * (4664127018548457988970950619437120280201699516279627221258818915673833789704417752167318956675659800652076672115744791978406389584516034388460327532777665766289 : Int) = (77573584515344204722419782337901672177343377087259440856650834715798850973971274924806621451459930502313350518785516873367763659581059327434115996783 : Int) * 1915195467729 * 2435326888110844034040388274698061003684911627139584622395131079300838399955395549502851659103306002742208138338641472530979395905928204023385288641 := rfl
  have hBridge32 : ((-q11EdgeS002G031082F04LogY) * q11EdgeS002G031082F04LogP6) = N3.frac (77573584515344204722419782337901672177343377087259440856650834715798850973971274924806621451459930502313350518785516873367763659581059327434115996783) (4664127018548457988970950619437120280201699516279627221258818915673833789704417752167318956675659800652076672115744791978406389584516034388460327532777665766289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1915195467729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-283827787823 : Int) * (-283827787823 : Int) * (3667973679609703080417441 : Int) = (80558213140497907079329 : Int) * 1915195467729 * 1915195467729 := rfl
  have hBridge37 : (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) = N3.frac (80558213140497907079329) (3667973679609703080417441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G031082F04LogY ^ 2) = (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogY) := pow_two q11EdgeS002G031082F04LogY
  have hBridge39 : (q11EdgeS002G031082F04LogY ^ 2) = N3.frac (80558213140497907079329) (3667973679609703080417441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3667973679609703080417441 - (80558213140497907079329 : Int) * 1) * (3667973679609703080417441 : Int) = (3587415466469205173338112 : Int) * 1 * 3667973679609703080417441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G031082F04LogY ^ 2)) = N3.frac (3587415466469205173338112) (3667973679609703080417441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4664127018548457988970950619437120280201699516279627221258818915673833789704417752167318956675659800652076672115744791978406389584516034388460327532777665766289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3667973679609703080417441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4561690695037390075453366485673834525752273299999204404485099130660133953201201479520368146618136050454544336981286508797723395436874875289940870700769893941248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3587415466469205173338112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (77573584515344204722419782337901672177343377087259440856650834715798850973971274924806621451459930502313350518785516873367763659581059327434115996783 : Int) * 3667973679609703080417441 * (4561690695037390075453366485673834525752273299999204404485099130660133953201201479520368146618136050454544336981286508797723395436874875289940870700769893941248 : Int) = (77573584515344204722419782337901672177343377087259440856650834715798850973971274924806621451459930502313350518785516873367763659581059327434115996783 : Int) * 4664127018548457988970950619437120280201699516279627221258818915673833789704417752167318956675659800652076672115744791978406389584516034388460327532777665766289 * (3587415466469205173338112 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G031082F04LogY) * q11EdgeS002G031082F04LogP6) / ((1 : Rat) - (q11EdgeS002G031082F04LogY ^ 2))) = N3.frac (77573584515344204722419782337901672177343377087259440856650834715798850973971274924806621451459930502313350518785516873367763659581059327434115996783) (4561690695037390075453366485673834525752273299999204404485099130660133953201201479520368146618136050454544336981286508797723395436874875289940870700769893941248) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4561690695037390075453366485673834525752273299999204404485099130660133953201201479520368146618136050454544336981286508797723395436874875289940870700769893941248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2280845347518695037726683242836917262876136649999602202242549565330066976600600739760184073309068025227272168490643254398861697718437437644970435350384946970624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (77573584515344204722419782337901672177343377087259440856650834715798850973971274924806621451459930502313350518785516873367763659581059327434115996783 : Int) * (2280845347518695037726683242836917262876136649999602202242549565330066976600600739760184073309068025227272168490643254398861697718437437644970435350384946970624 : Int) = (77573584515344204722419782337901672177343377087259440856650834715798850973971274924806621451459930502313350518785516873367763659581059327434115996783 : Int) * 1 * 4561690695037390075453366485673834525752273299999204404485099130660133953201201479520368146618136050454544336981286508797723395436874875289940870700769893941248 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G031082F04LogY) * q11EdgeS002G031082F04LogP6) / ((1 : Rat) - (q11EdgeS002G031082F04LogY ^ 2)))) = N3.frac (77573584515344204722419782337901672177343377087259440856650834715798850973971274924806621451459930502313350518785516873367763659581059327434115996783) (2280845347518695037726683242836917262876136649999602202242549565330066976600600739760184073309068025227272168490643254398861697718437437644970435350384946970624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G031082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G031082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G031082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G031082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((407841919977 : Int) * 1099511627776 - (815683839953 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G031082F04LogUp - q11EdgeS002G031082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (815683839953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (815683839953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (815683839953 : Int) = (1 : Int) * 1099511627776 * (815683839953 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G031082F04LogUp - q11EdgeS002G031082F04LogDown) / q11EdgeS002G031082F04LogDown) = N3.frac (1) (815683839953) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (54395425527705944260981087017768010209356004163305090658617862094620281316928925762764060052366783246300227866645633031261942210800678185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2280845347518695037726683242836917262876136649999602202242549565330066976600600739760184073309068025227272168490643254398861697718437437644970435350384946970624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (878125458794697589524773048492213146207312610249846847863381582652075785991231284807670868223991189712499784868897652943561753621598413493313617609898204583690240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-16242177966580195634012794991666829748027387452953097632101538297541508863268381615733446559337422912344092035668957240022873031041177128 : Int) * 2280845347518695037726683242836917262876136649999602202242549565330066976600600739760184073309068025227272168490643254398861697718437437644970435350384946970624 - (77573584515344204722419782337901672177343377087259440856650834715798850973971274924806621451459930502313350518785516873367763659581059327434115996783 : Int) * 54395425527705944260981087017768010209356004163305090658617862094620281316928925762764060052366783246300227866645633031261942210800678185) * (878125458794697589524773048492213146207312610249846847863381582652075785991231284807670868223991189712499784868897652943561753621598413493313617609898204583690240 : Int) = (-262203482038913954975731571439202099597959202596901867812282205327593672091096799511585529326061895384564552761719431051891778115191832218899641145384383971721967 : Int) * 54395425527705944260981087017768010209356004163305090658617862094620281316928925762764060052366783246300227866645633031261942210800678185 * 2280845347518695037726683242836917262876136649999602202242549565330066976600600739760184073309068025227272168490643254398861697718437437644970435350384946970624 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082F04LogY) * q11EdgeS002G031082F04LogP6) / ((1 : Rat) - (q11EdgeS002G031082F04LogY ^ 2))))) = N3.frac (-262203482038913954975731571439202099597959202596901867812282205327593672091096799511585529326061895384564552761719431051891778115191832218899641145384383971721967) (878125458794697589524773048492213146207312610249846847863381582652075785991231284807670868223991189712499784868897652943561753621598413493313617609898204583690240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G031082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (878125458794697589524773048492213146207312610249846847863381582652075785991231284807670868223991189712499784868897652943561753621598413493313617609898204583690240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (83744569663495787575223259782048525448542843842491802965486677422721460913775566559569441625975722285509088980569615644794631349716035222369539032926388224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-262203482038913954975731571439202099597959202596901867812282205327593672091096799511585529326061895384564552761719431051891778115191832218899641145384383971721967 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 878125458794697589524773048492213146207312610249846847863381582652075785991231284807670868223991189712499784868897652943561753621598413493313617609898204583690240) * (83744569663495787575223259782048525448542843842491802965486677422721460913775566559569441625975722285509088980569615644794631349716035222369539032926388224000000000000000000000 : Int) = (323278201447468226833923764672035339514279098248561198978848278405197696208750765982328296056962490790986971564356314839607656507485307124275619519404421656888030729490508523073 : Int) * 878125458794697589524773048492213146207312610249846847863381582652075785991231284807670868223991189712499784868897652943561753621598413493313617609898204583690240 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082F04LogY) * q11EdgeS002G031082F04LogP6) / ((1 : Rat) - (q11EdgeS002G031082F04LogY ^ 2))))) + ((q11EdgeS002G031082F04LogK : Rat) * L2.lo)) = N3.frac (323278201447468226833923764672035339514279098248561198978848278405197696208750765982328296056962490790986971564356314839607656507485307124275619519404421656888030729490508523073) (83744569663495787575223259782048525448542843842491802965486677422721460913775566559569441625975722285509088980569615644794631349716035222369539032926388224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (54395425527705944260981087017768010209356004163305090658617862094620281316928925762764060052366783246300227866645633031261942210800678185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2280845347518695037726683242836917262876136649999602202242549565330066976600600739760184073309068025227272168490643254398861697718437437644970435350384946970624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (878125458794697589524773048492213146207312610249846847863381582652075785991231284807670868223991189712499784868897652943561753621598413493313617609898204583690240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-16242177966580195634012794991666829748027387452953097632101538297541508863268381615733446559337422912344092035668957240022873031041177128 : Int) * 2280845347518695037726683242836917262876136649999602202242549565330066976600600739760184073309068025227272168490643254398861697718437437644970435350384946970624 + (77573584515344204722419782337901672177343377087259440856650834715798850973971274924806621451459930502313350518785516873367763659581059327434115996783 : Int) * 54395425527705944260981087017768010209356004163305090658617862094620281316928925762764060052366783246300227866645633031261942210800678185) * (878125458794697589524773048492213146207312610249846847863381582652075785991231284807670868223991189712499784868897652943561753621598413493313617609898204583690240 : Int) = (-262203481979182294898916533802938867197774915020347467455092435867972529359931684261627647633960796866940406274938151152426930122698654201022225463260114654199057 : Int) * 54395425527705944260981087017768010209356004163305090658617862094620281316928925762764060052366783246300227866645633031261942210800678185 * 2280845347518695037726683242836917262876136649999602202242549565330066976600600739760184073309068025227272168490643254398861697718437437644970435350384946970624 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082F04LogY) * q11EdgeS002G031082F04LogP6) / ((1 : Rat) - (q11EdgeS002G031082F04LogY ^ 2))))) = N3.frac (-262203481979182294898916533802938867197774915020347467455092435867972529359931684261627647633960796866940406274938151152426930122698654201022225463260114654199057) (878125458794697589524773048492213146207312610249846847863381582652075785991231284807670868223991189712499784868897652943561753621598413493313617609898204583690240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (878125458794697589524773048492213146207312610249846847863381582652075785991231284807670868223991189712499784868897652943561753621598413493313617609898204583690240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (815683839953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (878125458794697589524773048492213146207312610249846847863381582652075785991231284807670868223991189712499784868897652943561753621598413493313617609898204583690240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-262203481979182294898916533802938867197774915020347467455092435867972529359931684261627647633960796866940406274938151152426930122698654201022225463260114654199057 : Int) * 815683839953 + (1 : Int) * 878125458794697589524773048492213146207312610249846847863381582652075785991231284807670868223991189712499784868897652943561753621598413493313617609898204583690240) * (878125458794697589524773048492213146207312610249846847863381582652075785991231284807670868223991189712499784868897652943561753621598413493313617609898204583690240 : Int) = (-262203481978105743647336883164832543271481106906234134534811492831125574165399593641646455479967912933550654757264565629144335517737688319860764902869581155400977 : Int) * 878125458794697589524773048492213146207312610249846847863381582652075785991231284807670868223991189712499784868897652943561753621598413493313617609898204583690240 * 815683839953 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082F04LogY) * q11EdgeS002G031082F04LogP6) / ((1 : Rat) - (q11EdgeS002G031082F04LogY ^ 2))))) + ((q11EdgeS002G031082F04LogUp - q11EdgeS002G031082F04LogDown) / q11EdgeS002G031082F04LogDown)) = N3.frac (-262203481978105743647336883164832543271481106906234134534811492831125574165399593641646455479967912933550654757264565629144335517737688319860764902869581155400977) (878125458794697589524773048492213146207312610249846847863381582652075785991231284807670868223991189712499784868897652943561753621598413493313617609898204583690240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G031082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (878125458794697589524773048492213146207312610249846847863381582652075785991231284807670868223991189712499784868897652943561753621598413493313617609898204583690240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (83744569663495787575223259782048525448542843842491802965486677422721460913775566559569441625975722285509088980569615644794631349716035222369539032926388224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-262203481978105743647336883164832543271481106906234134534811492831125574165399593641646455479967912933550654757264565629144335517737688319860764902869581155400977 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 878125458794697589524773048492213146207312610249846847863381582652075785991231284807670868223991189712499784868897652943561753621598413493313617609898204583690240) * (83744569663495787575223259782048525448542843842491802965486677422721460913775566559569441625975722285509088980569615644794631349716035222369539032926388224000000000000000000000 : Int) = (323278201453267349771475591247041609146964448092694672580639144127660081292223732688208606932096135863910624519773834653242761765155474076094109239200067685147391205570391071167 : Int) * 878125458794697589524773048492213146207312610249846847863381582652075785991231284807670868223991189712499784868897652943561753621598413493313617609898204583690240 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082F04LogY) * q11EdgeS002G031082F04LogP6) / ((1 : Rat) - (q11EdgeS002G031082F04LogY ^ 2))))) + ((q11EdgeS002G031082F04LogUp - q11EdgeS002G031082F04LogDown) / q11EdgeS002G031082F04LogDown)) + ((q11EdgeS002G031082F04LogK : Rat) * L2.hi)) = N3.frac (323278201453267349771475591247041609146964448092694672580639144127660081292223732688208606932096135863910624519773834653242761765155474076094109239200067685147391205570391071167) (83744569663495787575223259782048525448542843842491802965486677422721460913775566559569441625975722285509088980569615644794631349716035222369539032926388224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (83744569663495787575223259782048525448542843842491802965486677422721460913775566559569441625975722285509088980569615644794631349716035222369539032926388224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4244432121703 : Int) * 83744569663495787575223259782048525448542843842491802965486677422721460913775566559569441625975722285509088980569615644794631349716035222369539032926388224000000000000000000000 ≤ (323278201447468226833923764672035339514279098248561198978848278405197696208750765982328296056962490790986971564356314839607656507485307124275619519404421656888030729490508523073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67315034300075081003366715080532070364062132001254047732550090920485487922411189312129569922252021044325798230859216358899199172553978009369727407831604481217753345995883675648 rfl
  have hInt115 : (323278201447468226833923764672035339514279098248561198978848278405197696208750765982328296056962490790986971564356314839607656507485307124275619519404421656888030729490508523073 : Int) * 1099511627776 < ((4244432121703 : Int)+1) * 83744569663495787575223259782048525448542843842491802965486677422721460913775566559569441625975722285509088980569615644794631349716035222369539032926388224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16429535363420706571856544701516455084480711841237755232936586502235972991364377247439871703723701241183290749710399285895432177162057212999811625094783742782246654004116324351 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082F04LogY) * q11EdgeS002G031082F04LogP6) / ((1 : Rat) - (q11EdgeS002G031082F04LogY ^ 2))))) + ((q11EdgeS002G031082F04LogK : Rat) * L2.lo))) = N3.frac (4244432121703) 1099511627776 := root129_rdn_cert (4244432121703 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (83744569663495787575223259782048525448542843842491802965486677422721460913775566559569441625975722285509088980569615644794631349716035222369539032926388224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4244432121780 : Int)-1) * 83744569663495787575223259782048525448542843842491802965486677422721460913775566559569441625975722285509088980569615644794631349716035222369539032926388224000000000000000000000 < (323278201453267349771475591247041609146964448092694672580639144127660081292223732688208606932096135863910624519773834653242761765155474076094109239200067685147391205570391071167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78930840615142859133597452884270757426029444086077421588421876854357716549781372131961182022625011728865403706235168912528391101763096215717655514384832420567725207724429934591 rfl
  have hInt119 : (323278201453267349771475591247041609146964448092694672580639144127660081292223732688208606932096135863910624519773834653242761765155474076094109239200067685147391205570391071167 : Int) * 1099511627776 ≤ (4244432121780 : Int) * 83744569663495787575223259782048525448542843842491802965486677422721460913775566559569441625975722285509088980569615644794631349716035222369539032926388224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4813729048352928441625806897777768022513399756414381377064800568363744363994194427608259603350710556643685274334446732266240247952939006651883518541555803432274792275570065408 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082F04LogY) * q11EdgeS002G031082F04LogP6) / ((1 : Rat) - (q11EdgeS002G031082F04LogY ^ 2))))) + ((q11EdgeS002G031082F04LogUp - q11EdgeS002G031082F04LogDown) / q11EdgeS002G031082F04LogDown)) + ((q11EdgeS002G031082F04LogK : Rat) * L2.hi))) = N3.frac (4244432121780) 1099511627776 := root129_rup_cert (4244432121780 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G031082F04LogPositive.lo = N3.frac (4244432121703) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G031082F04LogPositive.hi = N3.frac (1061108030445) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4244432121703 : Int) * 1099511627776 = (4244432121703 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082F04LogY) * q11EdgeS002G031082F04LogP6) / ((1 : Rat) - (q11EdgeS002G031082F04LogY ^ 2))))) + ((q11EdgeS002G031082F04LogK : Rat) * L2.lo))) = q11EdgeS002G031082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4244432121780 : Int) * 274877906944 = (1061108030445 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G031082F04LogY * q11EdgeS002G031082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082F04LogY) * q11EdgeS002G031082F04LogP6) / ((1 : Rat) - (q11EdgeS002G031082F04LogY ^ 2))))) + ((q11EdgeS002G031082F04LogUp - q11EdgeS002G031082F04LogDown) / q11EdgeS002G031082F04LogDown)) + ((q11EdgeS002G031082F04LogK : Rat) * L2.hi))) = q11EdgeS002G031082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G031082F04LogValue : QI := ⟨((4244432121703 : Rat) / 1099511627776), ((1061108030445 : Rat) / 274877906944)⟩
theorem q11EdgeS002G031082F04LogValue_exact : logI q11EdgeS002G031082F04LogArgument = q11EdgeS002G031082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G031082F04LogArgument q11EdgeS002G031082F04LogK q11EdgeS002G031082F04LogPositive q11EdgeS002G031082F04LogValue q11EdgeS002G031082F04LogK_exact q11EdgeS002G031082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F04LogArgument = N3.frac (3083487744618817820331536519079566549161) (64944177496557835733102512254025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64944177496557835733102512254025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64944177496557835733102512254024999999 rfl
  have hInt7 : (0 : Int) * 64944177496557835733102512254025000000 < (3083487744618817820331536519079566549161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3083487744618817820331536519079566549160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G031082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082F04LogPositive.lo = N3.frac (4244432121703) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G031082F04LogPositive.hi = N3.frac (1061108030445) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G031082F04LogValue.lo = N3.frac (4244432121703) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G031082F04LogValue.hi = N3.frac (1061108030445) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4244432121703 : Int) * 1099511627776 = (4244432121703 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G031082F04LogPositive.lo = q11EdgeS002G031082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1061108030445 : Int) * 274877906944 = (1061108030445 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G031082F04LogPositive.hi = q11EdgeS002G031082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G031082F04AtanMagnitude : Rat := ((55506946664945913869 : Rat) / 1570546578000000000)
def q11EdgeS002G031082F04AtanReduced : Rat := ((1570546578000000000 : Rat) / 55506946664945913869)
def q11EdgeS002G031082F04AtanRatio : Rat := ((1570546578000000000 : Rat) / 55506946664945913869)
def q11EdgeS002G031082F04AtanDown : Rat := ((31110236253 : Rat) / 1099511627776)
def q11EdgeS002G031082F04AtanUp : Rat := ((15555118127 : Rat) / 549755813888)
def q11EdgeS002G031082F04AtanIndex : Nat := 0
theorem q11EdgeS002G031082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G031082F04AtanArgument = q11EdgeS002G031082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G031082F04AtanArgument = N3.frac (55506946664945913869) (1570546578000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt5 : (0 : Int) * 1570546578000000000 ≤ (55506946664945913869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55506946664945913869 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G031082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G031082F04AtanMagnitude = N3.frac (55506946664945913869) (1570546578000000000) := rfl
  have hInt8 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (55506946664945913869 : Int) * 1570546578000000000 = (55506946664945913869 : Int) * 1570546578000000000 := rfl
  have hBridge11 : q11EdgeS002G031082F04AtanArgument = q11EdgeS002G031082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G031082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G031082F04AtanMagnitude = q11EdgeS002G031082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G031082F04AtanMagnitude = N3.frac (55506946664945913869) (1570546578000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt5 : (1 : Int) * 1570546578000000000 < (55506946664945913869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53936400086945913868 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G031082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55506946664945913869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (55506946664945913869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1570546578000000000 * (55506946664945913869 : Int) = (1570546578000000000 : Int) * 1 * (55506946664945913869 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G031082F04AtanMagnitude) = N3.frac (1570546578000000000) (55506946664945913869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G031082F04AtanReduced = N3.frac (1570546578000000000) (55506946664945913869) := rfl
  have hInt14 : (55506946664945913869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (55506946664945913869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1570546578000000000 : Int) * 55506946664945913869 = (1570546578000000000 : Int) * 55506946664945913869 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G031082F04AtanMagnitude) = q11EdgeS002G031082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G031082F04AtanIndex_exact : atIdx q11EdgeS002G031082F04AtanReduced = q11EdgeS002G031082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G031082F04AtanReduced = N3.frac (1570546578000000000) (55506946664945913869) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (55506946664945913869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55506946664945913868 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1570546578000000000 : Int) * 8 < (1 : Int) * 55506946664945913869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42942574040945913868 rfl
  have hBridge13 : q11EdgeS002G031082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G031082F04AtanIndex]
theorem q11EdgeS002G031082F04AtanRatio_exact : (q11EdgeS002G031082F04AtanReduced - (q11EdgeS002G031082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G031082F04AtanReduced * ((q11EdgeS002G031082F04AtanIndex : Rat) / 4)) = q11EdgeS002G031082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G031082F04AtanReduced = N3.frac (1570546578000000000) (55506946664945913869) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G031082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G031082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G031082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G031082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (55506946664945913869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55506946664945913869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1570546578000000000 : Int) * 1 - (0 : Int) * 55506946664945913869) * (55506946664945913869 : Int) = (1570546578000000000 : Int) * 55506946664945913869 * 1 := rfl
  have hBridge16 : (q11EdgeS002G031082F04AtanReduced - ((q11EdgeS002G031082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1570546578000000000) (55506946664945913869) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (55506946664945913869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1570546578000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 55506946664945913869 * 1 := rfl
  have hBridge22 : (q11EdgeS002G031082F04AtanReduced * ((q11EdgeS002G031082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G031082F04AtanReduced * ((q11EdgeS002G031082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (55506946664945913869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55506946664945913869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1570546578000000000 : Int) * 1 * (55506946664945913869 : Int) = (1570546578000000000 : Int) * 55506946664945913869 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082F04AtanReduced - ((q11EdgeS002G031082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082F04AtanReduced * ((q11EdgeS002G031082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1570546578000000000) (55506946664945913869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G031082F04AtanRatio = N3.frac (1570546578000000000) (55506946664945913869) := rfl
  have hInt35 : (55506946664945913869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (55506946664945913869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1570546578000000000 : Int) * 55506946664945913869 = (1570546578000000000 : Int) * 55506946664945913869 := rfl
  have hBridge38 : ((q11EdgeS002G031082F04AtanReduced - ((q11EdgeS002G031082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082F04AtanReduced * ((q11EdgeS002G031082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G031082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G031082F04AtanDown_exact : rdn q11EdgeS002G031082F04AtanRatio = q11EdgeS002G031082F04AtanDown := by
  have hBridge1 : q11EdgeS002G031082F04AtanRatio = N3.frac (1570546578000000000) (55506946664945913869) := rfl
  have hInt2 : 0 < (55506946664945913869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (31110236253 : Int) * 55506946664945913869 ≤ (1570546578000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45668736596420707143 rfl
  have hInt4 : (1570546578000000000 : Int) * 1099511627776 < ((31110236253 : Int)+1) * 55506946664945913869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9838210068525206725 rfl
  have hBridge5 : (rdn q11EdgeS002G031082F04AtanRatio) = N3.frac (31110236253) 1099511627776 := root129_rdn_cert (31110236253 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082F04AtanDown = N3.frac (31110236253) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31110236253 : Int) * 1099511627776 = (31110236253 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G031082F04AtanRatio) = q11EdgeS002G031082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G031082F04AtanUp_exact : rup q11EdgeS002G031082F04AtanRatio = q11EdgeS002G031082F04AtanUp := by
  have hBridge1 : q11EdgeS002G031082F04AtanRatio = N3.frac (1570546578000000000) (55506946664945913869) := rfl
  have hInt2 : 0 < (55506946664945913869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((31110236254 : Int)-1) * 55506946664945913869 < (1570546578000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45668736596420707142 rfl
  have hInt4 : (1570546578000000000 : Int) * 1099511627776 ≤ (31110236254 : Int) * 55506946664945913869 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9838210068525206726 rfl
  have hBridge5 : (rup q11EdgeS002G031082F04AtanRatio) = N3.frac (31110236254) 1099511627776 := root129_rup_cert (31110236254 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082F04AtanUp = N3.frac (15555118127) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31110236254 : Int) * 549755813888 = (15555118127 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G031082F04AtanRatio) = q11EdgeS002G031082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G031082F04AtanH0 : Rat := ((993901025875286673869481596434321142192817626643067833270058912933663900832086035363312758769199407402150401238237285624997 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G031082F04AtanH1 : Rat := ((821960215967675214310591814748549335293848451911122874039679048417767782499671640272542050295654921 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G031082F04AtanH2 : Rat := ((135969474366677158316159215613131891267048558097429292165958928874405623957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G031082F04AtanH3 : Rat := ((16066514097299486379669345265545967074526686637751 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G031082F04AtanH4 : Rat := ((13289473394563463642447855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G031082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082F04AtanP1 : Rat := ((967846799717475480009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G031082F04AtanP2 : Rat := ((936727427723359094890169346796144958640081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G031082F04AtanP3 : Rat := ((906608643129635918360400579532769834987651879421756567341640729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G031082F04AtanP4 : Rat := ((877458273849220937030282739797572142454352894327762319434750701482068286132899686561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G031082F04AtanP5 : Rat := ((849245182230588688766378079664524977751268172791753387927028679303735295734239461525485329221399121459049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G031082F04AtanP6 : Rat := ((821939231797359537074368580022380512339791819328138587784827568445014641868258822750523660562939575975363513137553073711651441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G031082F04AtanH6_exact : hsum (-q11EdgeS002G031082F04AtanDown ^ 2) 6 0 = q11EdgeS002G031082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G031082F04AtanDown = N3.frac (31110236253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31110236253 : Int) * (31110236253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (967846799717475480009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F04AtanDown ^ 2) = (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) := pow_two q11EdgeS002G031082F04AtanDown
  have hBridge8 : (q11EdgeS002G031082F04AtanDown ^ 2) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F04AtanDown ^ 2)) = N3.frac (-967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G031082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G031082F04AtanH5_exact : hsum (-q11EdgeS002G031082F04AtanDown ^ 2) 5 1 = q11EdgeS002G031082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G031082F04AtanDown = N3.frac (31110236253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31110236253 : Int) * (31110236253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (967846799717475480009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F04AtanDown ^ 2) = (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) := pow_two q11EdgeS002G031082F04AtanDown
  have hBridge8 : (q11EdgeS002G031082F04AtanDown ^ 2) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F04AtanDown ^ 2)) = N3.frac (-967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-967846799717475480009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F04AtanDown ^ 2)) * q11EdgeS002G031082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082F04AtanDown ^ 2)) * q11EdgeS002G031082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082F04AtanDown ^ 2)) * q11EdgeS002G031082F04AtanH6)) = q11EdgeS002G031082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F04AtanDown ^ 2) 5 0 q11EdgeS002G031082F04AtanH6 q11EdgeS002G031082F04AtanH5 q11EdgeS002G031082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9efc5761313e796d : q11EdgeS002G031082F04AtanH4 = N3.frac (13289473394563463642447855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G031082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F04AtanH4_exact : hsum (-q11EdgeS002G031082F04AtanDown ^ 2) 4 2 = q11EdgeS002G031082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G031082F04AtanDown = N3.frac (31110236253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31110236253 : Int) * (31110236253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (967846799717475480009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F04AtanDown ^ 2) = (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) := pow_two q11EdgeS002G031082F04AtanDown
  have hBridge8 : (q11EdgeS002G031082F04AtanDown ^ 2) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F04AtanDown ^ 2)) = N3.frac (-967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F04AtanH4 = N3.frac (13289473394563463642447855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9efc5761313e796d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-967846799717475480009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-967846799717475480009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F04AtanDown ^ 2)) * q11EdgeS002G031082F04AtanH5) = N3.frac (-967846799717475480009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-967846799717475480009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13289473394563463642447855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082F04AtanDown ^ 2)) * q11EdgeS002G031082F04AtanH5)) = N3.frac (13289473394563463642447855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13289473394563463642447855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13289473394563463642447855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082F04AtanDown ^ 2)) * q11EdgeS002G031082F04AtanH5)) = q11EdgeS002G031082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F04AtanDown ^ 2) 4 1 q11EdgeS002G031082F04AtanH5 q11EdgeS002G031082F04AtanH4 q11EdgeS002G031082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_eb3ad6308578169b : q11EdgeS002G031082F04AtanH3 = N3.frac (16066514097299486379669345265545967074526686637751) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G031082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F04AtanH3_exact : hsum (-q11EdgeS002G031082F04AtanDown ^ 2) 3 3 = q11EdgeS002G031082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G031082F04AtanDown = N3.frac (31110236253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31110236253 : Int) * (31110236253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (967846799717475480009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F04AtanDown ^ 2) = (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) := pow_two q11EdgeS002G031082F04AtanDown
  have hBridge8 : (q11EdgeS002G031082F04AtanDown ^ 2) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F04AtanDown ^ 2)) = N3.frac (-967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F04AtanH3 = N3.frac (16066514097299486379669345265545967074526686637751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb3ad6308578169b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F04AtanH4 = N3.frac (13289473394563463642447855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9efc5761313e796d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-967846799717475480009 : Int) * (13289473394563463642447855 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1429130477206531510169699190449448812653047855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F04AtanDown ^ 2)) * q11EdgeS002G031082F04AtanH4) = N3.frac (-1429130477206531510169699190449448812653047855) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1429130477206531510169699190449448812653047855 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16066514097299486379669345265545967074526686637751 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082F04AtanDown ^ 2)) * q11EdgeS002G031082F04AtanH4)) = N3.frac (16066514097299486379669345265545967074526686637751) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16066514097299486379669345265545967074526686637751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16066514097299486379669345265545967074526686637751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082F04AtanDown ^ 2)) * q11EdgeS002G031082F04AtanH4)) = q11EdgeS002G031082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F04AtanDown ^ 2) 3 2 q11EdgeS002G031082F04AtanH4 q11EdgeS002G031082F04AtanH3 q11EdgeS002G031082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4984e5c3254d1270 : q11EdgeS002G031082F04AtanH2 = N3.frac (135969474366677158316159215613131891267048558097429292165958928874405623957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G031082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F04AtanH2_exact : hsum (-q11EdgeS002G031082F04AtanDown ^ 2) 2 4 = q11EdgeS002G031082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G031082F04AtanDown = N3.frac (31110236253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31110236253 : Int) * (31110236253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (967846799717475480009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F04AtanDown ^ 2) = (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) := pow_two q11EdgeS002G031082F04AtanDown
  have hBridge8 : (q11EdgeS002G031082F04AtanDown ^ 2) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F04AtanDown ^ 2)) = N3.frac (-967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F04AtanH2 = N3.frac (135969474366677158316159215613131891267048558097429292165958928874405623957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4984e5c3254d1270
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F04AtanH3 = N3.frac (16066514097299486379669345265545967074526686637751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb3ad6308578169b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-967846799717475480009 : Int) * (16066514097299486379669345265545967074526686637751 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-15549924251687012350938388814566890333540392398673521880949725025219759 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F04AtanDown ^ 2)) * q11EdgeS002G031082F04AtanH3) = N3.frac (-15549924251687012350938388814566890333540392398673521880949725025219759) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-15549924251687012350938388814566890333540392398673521880949725025219759 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135969474366677158316159215613131891267048558097429292165958928874405623957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082F04AtanDown ^ 2)) * q11EdgeS002G031082F04AtanH3)) = N3.frac (135969474366677158316159215613131891267048558097429292165958928874405623957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135969474366677158316159215613131891267048558097429292165958928874405623957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135969474366677158316159215613131891267048558097429292165958928874405623957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082F04AtanDown ^ 2)) * q11EdgeS002G031082F04AtanH3)) = q11EdgeS002G031082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F04AtanDown ^ 2) 2 3 q11EdgeS002G031082F04AtanH3 q11EdgeS002G031082F04AtanH2 q11EdgeS002G031082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0388f9ea5c072efd : q11EdgeS002G031082F04AtanH1 = N3.frac (821960215967675214310591814748549335293848451911122874039679048417767782499671640272542050295654921) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G031082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F04AtanH1_exact : hsum (-q11EdgeS002G031082F04AtanDown ^ 2) 1 5 = q11EdgeS002G031082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G031082F04AtanDown = N3.frac (31110236253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31110236253 : Int) * (31110236253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (967846799717475480009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F04AtanDown ^ 2) = (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) := pow_two q11EdgeS002G031082F04AtanDown
  have hBridge8 : (q11EdgeS002G031082F04AtanDown ^ 2) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F04AtanDown ^ 2)) = N3.frac (-967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F04AtanH1 = N3.frac (821960215967675214310591814748549335293848451911122874039679048417767782499671640272542050295654921) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0388f9ea5c072efd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F04AtanH2 = N3.frac (135969474366677158316159215613131891267048558097429292165958928874405623957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4984e5c3254d1270
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-967846799717475480009 : Int) * (135969474366677158316159215613131891267048558097429292165958928874405623957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-131597620625055803830514042242742942730929732062814129977323531262270641958323828766117724975613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F04AtanDown ^ 2)) * q11EdgeS002G031082F04AtanH2) = N3.frac (-131597620625055803830514042242742942730929732062814129977323531262270641958323828766117724975613) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-131597620625055803830514042242742942730929732062814129977323531262270641958323828766117724975613 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821960215967675214310591814748549335293848451911122874039679048417767782499671640272542050295654921 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082F04AtanDown ^ 2)) * q11EdgeS002G031082F04AtanH2)) = N3.frac (821960215967675214310591814748549335293848451911122874039679048417767782499671640272542050295654921) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821960215967675214310591814748549335293848451911122874039679048417767782499671640272542050295654921 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821960215967675214310591814748549335293848451911122874039679048417767782499671640272542050295654921 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082F04AtanDown ^ 2)) * q11EdgeS002G031082F04AtanH2)) = q11EdgeS002G031082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F04AtanDown ^ 2) 1 4 q11EdgeS002G031082F04AtanH2 q11EdgeS002G031082F04AtanH1 q11EdgeS002G031082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6347179250a41aa9 : q11EdgeS002G031082F04AtanH0 = N3.frac (993901025875286673869481596434321142192817626643067833270058912933663900832086035363312758769199407402150401238237285624997) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G031082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F04AtanH0_exact : hsum (-q11EdgeS002G031082F04AtanDown ^ 2) 0 6 = q11EdgeS002G031082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G031082F04AtanDown = N3.frac (31110236253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31110236253 : Int) * (31110236253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (967846799717475480009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082F04AtanDown ^ 2) = (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) := pow_two q11EdgeS002G031082F04AtanDown
  have hBridge8 : (q11EdgeS002G031082F04AtanDown ^ 2) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082F04AtanDown ^ 2)) = N3.frac (-967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082F04AtanH0 = N3.frac (993901025875286673869481596434321142192817626643067833270058912933663900832086035363312758769199407402150401238237285624997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6347179250a41aa9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082F04AtanH1 = N3.frac (821960215967675214310591814748549335293848451911122874039679048417767782499671640272542050295654921) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0388f9ea5c072efd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-967846799717475480009 : Int) * (821960215967675214310591814748549335293848451911122874039679048417767782499671640272542050295654921 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-265177188173133148047284786838429424119103596183219169744939334485433644397824569100702243653657700672319971270499324763 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082F04AtanDown ^ 2)) * q11EdgeS002G031082F04AtanH1) = N3.frac (-265177188173133148047284786838429424119103596183219169744939334485433644397824569100702243653657700672319971270499324763) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-265177188173133148047284786838429424119103596183219169744939334485433644397824569100702243653657700672319971270499324763 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993901025875286673869481596434321142192817626643067833270058912933663900832086035363312758769199407402150401238237285624997 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082F04AtanDown ^ 2)) * q11EdgeS002G031082F04AtanH1)) = N3.frac (993901025875286673869481596434321142192817626643067833270058912933663900832086035363312758769199407402150401238237285624997) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993901025875286673869481596434321142192817626643067833270058912933663900832086035363312758769199407402150401238237285624997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993901025875286673869481596434321142192817626643067833270058912933663900832086035363312758769199407402150401238237285624997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082F04AtanDown ^ 2)) * q11EdgeS002G031082F04AtanH1)) = q11EdgeS002G031082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082F04AtanDown ^ 2) 0 5 q11EdgeS002G031082F04AtanH1 q11EdgeS002G031082F04AtanH0 q11EdgeS002G031082F04AtanH1_exact hBridge33
theorem q11EdgeS002G031082F04AtanP0_exact : (q11EdgeS002G031082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G031082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G031082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_22ca90da7507d55a : q11EdgeS002G031082F04AtanP1 = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G031082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F04AtanP1_exact : (q11EdgeS002G031082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G031082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G031082F04AtanP1 = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22ca90da7507d55a
  have hBridge2 : q11EdgeS002G031082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082F04AtanDown = N3.frac (31110236253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31110236253 : Int) * (31110236253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (967846799717475480009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F04AtanDown ^ 2) = (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) := pow_two q11EdgeS002G031082F04AtanDown
  have hBridge10 : (q11EdgeS002G031082F04AtanDown ^ 2) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (967846799717475480009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (967846799717475480009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F04AtanP0 * (q11EdgeS002G031082F04AtanDown ^ 2)) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (967846799717475480009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (967846799717475480009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F04AtanP0 * (q11EdgeS002G031082F04AtanDown ^ 2)) = q11EdgeS002G031082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F04AtanDown ^ 2) 0 q11EdgeS002G031082F04AtanP0 q11EdgeS002G031082F04AtanP1 q11EdgeS002G031082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b21a94a0e1fe96d4 : q11EdgeS002G031082F04AtanP2 = N3.frac (936727427723359094890169346796144958640081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G031082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F04AtanP2_exact : (q11EdgeS002G031082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G031082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G031082F04AtanP2 = N3.frac (936727427723359094890169346796144958640081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b21a94a0e1fe96d4
  have hBridge2 : q11EdgeS002G031082F04AtanP1 = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22ca90da7507d55a
  have hBridge3 : q11EdgeS002G031082F04AtanDown = N3.frac (31110236253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31110236253 : Int) * (31110236253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (967846799717475480009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F04AtanDown ^ 2) = (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) := pow_two q11EdgeS002G031082F04AtanDown
  have hBridge10 : (q11EdgeS002G031082F04AtanDown ^ 2) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (967846799717475480009 : Int) * (967846799717475480009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (936727427723359094890169346796144958640081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F04AtanP1 * (q11EdgeS002G031082F04AtanDown ^ 2)) = N3.frac (936727427723359094890169346796144958640081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (936727427723359094890169346796144958640081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (936727427723359094890169346796144958640081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F04AtanP1 * (q11EdgeS002G031082F04AtanDown ^ 2)) = q11EdgeS002G031082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F04AtanDown ^ 2) 1 q11EdgeS002G031082F04AtanP1 q11EdgeS002G031082F04AtanP2 q11EdgeS002G031082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_43a0de1a5802a0c6 : q11EdgeS002G031082F04AtanP3 = N3.frac (906608643129635918360400579532769834987651879421756567341640729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G031082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F04AtanP3_exact : (q11EdgeS002G031082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G031082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G031082F04AtanP3 = N3.frac (906608643129635918360400579532769834987651879421756567341640729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_43a0de1a5802a0c6
  have hBridge2 : q11EdgeS002G031082F04AtanP2 = N3.frac (936727427723359094890169346796144958640081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b21a94a0e1fe96d4
  have hBridge3 : q11EdgeS002G031082F04AtanDown = N3.frac (31110236253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31110236253 : Int) * (31110236253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (967846799717475480009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F04AtanDown ^ 2) = (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) := pow_two q11EdgeS002G031082F04AtanDown
  have hBridge10 : (q11EdgeS002G031082F04AtanDown ^ 2) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (936727427723359094890169346796144958640081 : Int) * (967846799717475480009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (906608643129635918360400579532769834987651879421756567341640729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F04AtanP2 * (q11EdgeS002G031082F04AtanDown ^ 2)) = N3.frac (906608643129635918360400579532769834987651879421756567341640729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (906608643129635918360400579532769834987651879421756567341640729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (906608643129635918360400579532769834987651879421756567341640729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F04AtanP2 * (q11EdgeS002G031082F04AtanDown ^ 2)) = q11EdgeS002G031082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F04AtanDown ^ 2) 2 q11EdgeS002G031082F04AtanP2 q11EdgeS002G031082F04AtanP3 q11EdgeS002G031082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_50e758ab5b8c0aad : q11EdgeS002G031082F04AtanP4 = N3.frac (877458273849220937030282739797572142454352894327762319434750701482068286132899686561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G031082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F04AtanP4_exact : (q11EdgeS002G031082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G031082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G031082F04AtanP4 = N3.frac (877458273849220937030282739797572142454352894327762319434750701482068286132899686561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_50e758ab5b8c0aad
  have hBridge2 : q11EdgeS002G031082F04AtanP3 = N3.frac (906608643129635918360400579532769834987651879421756567341640729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_43a0de1a5802a0c6
  have hBridge3 : q11EdgeS002G031082F04AtanDown = N3.frac (31110236253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31110236253 : Int) * (31110236253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (967846799717475480009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F04AtanDown ^ 2) = (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) := pow_two q11EdgeS002G031082F04AtanDown
  have hBridge10 : (q11EdgeS002G031082F04AtanDown ^ 2) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (906608643129635918360400579532769834987651879421756567341640729 : Int) * (967846799717475480009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (877458273849220937030282739797572142454352894327762319434750701482068286132899686561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F04AtanP3 * (q11EdgeS002G031082F04AtanDown ^ 2)) = N3.frac (877458273849220937030282739797572142454352894327762319434750701482068286132899686561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (877458273849220937030282739797572142454352894327762319434750701482068286132899686561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (877458273849220937030282739797572142454352894327762319434750701482068286132899686561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F04AtanP3 * (q11EdgeS002G031082F04AtanDown ^ 2)) = q11EdgeS002G031082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F04AtanDown ^ 2) 3 q11EdgeS002G031082F04AtanP3 q11EdgeS002G031082F04AtanP4 q11EdgeS002G031082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_829d2d99f3eece44 : q11EdgeS002G031082F04AtanP5 = N3.frac (849245182230588688766378079664524977751268172791753387927028679303735295734239461525485329221399121459049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G031082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F04AtanP5_exact : (q11EdgeS002G031082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G031082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G031082F04AtanP5 = N3.frac (849245182230588688766378079664524977751268172791753387927028679303735295734239461525485329221399121459049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_829d2d99f3eece44
  have hBridge2 : q11EdgeS002G031082F04AtanP4 = N3.frac (877458273849220937030282739797572142454352894327762319434750701482068286132899686561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_50e758ab5b8c0aad
  have hBridge3 : q11EdgeS002G031082F04AtanDown = N3.frac (31110236253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31110236253 : Int) * (31110236253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (967846799717475480009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F04AtanDown ^ 2) = (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) := pow_two q11EdgeS002G031082F04AtanDown
  have hBridge10 : (q11EdgeS002G031082F04AtanDown ^ 2) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (877458273849220937030282739797572142454352894327762319434750701482068286132899686561 : Int) * (967846799717475480009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (849245182230588688766378079664524977751268172791753387927028679303735295734239461525485329221399121459049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F04AtanP4 * (q11EdgeS002G031082F04AtanDown ^ 2)) = N3.frac (849245182230588688766378079664524977751268172791753387927028679303735295734239461525485329221399121459049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (849245182230588688766378079664524977751268172791753387927028679303735295734239461525485329221399121459049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (849245182230588688766378079664524977751268172791753387927028679303735295734239461525485329221399121459049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F04AtanP4 * (q11EdgeS002G031082F04AtanDown ^ 2)) = q11EdgeS002G031082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F04AtanDown ^ 2) 4 q11EdgeS002G031082F04AtanP4 q11EdgeS002G031082F04AtanP5 q11EdgeS002G031082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0c566b6c94858376 : q11EdgeS002G031082F04AtanP6 = N3.frac (821939231797359537074368580022380512339791819328138587784827568445014641868258822750523660562939575975363513137553073711651441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G031082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F04AtanP6_exact : (q11EdgeS002G031082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G031082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G031082F04AtanP6 = N3.frac (821939231797359537074368580022380512339791819328138587784827568445014641868258822750523660562939575975363513137553073711651441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0c566b6c94858376
  have hBridge2 : q11EdgeS002G031082F04AtanP5 = N3.frac (849245182230588688766378079664524977751268172791753387927028679303735295734239461525485329221399121459049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_829d2d99f3eece44
  have hBridge3 : q11EdgeS002G031082F04AtanDown = N3.frac (31110236253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31110236253 : Int) * (31110236253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (967846799717475480009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082F04AtanDown ^ 2) = (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanDown) := pow_two q11EdgeS002G031082F04AtanDown
  have hBridge10 : (q11EdgeS002G031082F04AtanDown ^ 2) = N3.frac (967846799717475480009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (849245182230588688766378079664524977751268172791753387927028679303735295734239461525485329221399121459049 : Int) * (967846799717475480009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (821939231797359537074368580022380512339791819328138587784827568445014641868258822750523660562939575975363513137553073711651441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082F04AtanP5 * (q11EdgeS002G031082F04AtanDown ^ 2)) = N3.frac (821939231797359537074368580022380512339791819328138587784827568445014641868258822750523660562939575975363513137553073711651441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (821939231797359537074368580022380512339791819328138587784827568445014641868258822750523660562939575975363513137553073711651441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (821939231797359537074368580022380512339791819328138587784827568445014641868258822750523660562939575975363513137553073711651441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082F04AtanP5 * (q11EdgeS002G031082F04AtanDown ^ 2)) = q11EdgeS002G031082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082F04AtanDown ^ 2) 5 q11EdgeS002G031082F04AtanP5 q11EdgeS002G031082F04AtanP6 q11EdgeS002G031082F04AtanP5_exact hBridge19
def q11EdgeS002G031082F04AtanSeries : QI := ⟨((485947613316748737198826441802514664527925039857569553386205572881972527228592219961448252362144948668286714604293838026939750247690799224508297171441082386803 : Rat) / (5005 * 2 ^ 520)), ((485947613332373088712847440159434951128413902813419510290336414582366621872985265013298967969242683017810232536824932289465435782256832308094900984188440458893 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G031082F04AtanShifted : QI := ⟨((485947613316748737198826441802514664527925039857569553386205572881972527228592219961448252362144948668286714604293838026939750247690799224508297171441082386803 : Rat) / (5005 * 2 ^ 520)), ((485947613332373088712847440159434951128413902813419510290336414582366621872985265013298967969242683017810232536824932289465435782256832308094900984188440458893 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G031082F04AtanPositive : QI := ⟨((505428462140042161920373129437533412432303204637514882895203409573214557337881532914347172187021862978542421769340989160829790276969759042449820495615610488408303646364312423 : Rat) / (95462799072265625 * 2 ^ 520)), ((505428462140340172776999960093190313613699687042306827199387648977767726656642238272564598957982878788587798459944389284076538354950791172114739255678663859414217047567326361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G031082F04AtanValue : QI := ⟨((1696006888059 : Rat) / 1099511627776), ((1696006888061 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_24d94cafa90b3b40 : q11EdgeS002G031082F04AtanSeries.lo = N3.frac (485947613316748737198826441802514664527925039857569553386205572881972527228592219961448252362144948668286714604293838026939750247690799224508297171441082386803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b11cf194873fa91b : q11EdgeS002G031082F04AtanSeries.hi = N3.frac (485947613332373088712847440159434951128413902813419510290336414582366621872985265013298967969242683017810232536824932289465435782256832308094900984188440458893) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F04AtanSeries_exact : atser q11EdgeS002G031082F04AtanRatio = q11EdgeS002G031082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G031082F04AtanRatio q11EdgeS002G031082F04AtanDown q11EdgeS002G031082F04AtanUp q11EdgeS002G031082F04AtanH0 q11EdgeS002G031082F04AtanP6 q11EdgeS002G031082F04AtanSeries
    q11EdgeS002G031082F04AtanDown_exact q11EdgeS002G031082F04AtanUp_exact q11EdgeS002G031082F04AtanH0_exact q11EdgeS002G031082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F04AtanDown = N3.frac (31110236253) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G031082F04AtanUp = N3.frac (15555118127) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G031082F04AtanH0 = N3.frac (993901025875286673869481596434321142192817626643067833270058912933663900832086035363312758769199407402150401238237285624997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6347179250a41aa9
  have hBridge7 : q11EdgeS002G031082F04AtanP6 = N3.frac (821939231797359537074368580022380512339791819328138587784827568445014641868258822750523660562939575975363513137553073711651441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0c566b6c94858376
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (31110236253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31110236253 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G031082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (31110236253 : Int) * (993901025875286673869481596434321142192817626643067833270058912933663900832086035363312758769199407402150401238237285624997 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (30920495727079234538182134151707333131291362844608587597736346332594641271783759842974772614038991063948495962760305693067097432416241 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanH0) = N3.frac (30920495727079234538182134151707333131291362844608587597736346332594641271783759842974772614038991063948495962760305693067097432416241) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31110236253 : Int) * (821939231797359537074368580022380512339791819328138587784827568445014641868258822750523660562939575975363513137553073711651441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (25570723686825185019966318955296393766354105312135083196711765583191933348565717277520442359579429184757201801265345409495799928297890573 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanP6) = N3.frac (25570723686825185019966318955296393766354105312135083196711765583191933348565717277520442359579429184757201801265345409495799928297890573) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (25570723686825185019966318955296393766354105312135083196711765583191933348565717277520442359579429184757201801265345409495799928297890573 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (25570723686825185019966318955296393766354105312135083196711765583191933348565717277520442359579429184757201801265345409495799928297890573 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanP6) / (13 : Rat)) = N3.frac (25570723686825185019966318955296393766354105312135083196711765583191933348565717277520442359579429184757201801265345409495799928297890573) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((30920495727079234538182134151707333131291362844608587597736346332594641271783759842974772614038991063948495962760305693067097432416241 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (25570723686825185019966318955296393766354105312135083196711765583191933348565717277520442359579429184757201801265345409495799928297890573 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (485947613316748737198826441802514664527925039857569553386205572881972527228592219961448252362144948668286714604293838026939750247690799224508297171441082386803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanH0) - ((q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanP6) / (13 : Rat))) = N3.frac (485947613316748737198826441802514664527925039857569553386205572881972527228592219961448252362144948668286714604293838026939750247690799224508297171441082386803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((30920495727079234538182134151707333131291362844608587597736346332594641271783759842974772614038991063948495962760305693067097432416241 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (25570723686825185019966318955296393766354105312135083196711765583191933348565717277520442359579429184757201801265345409495799928297890573 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (485947613316748737218515899041370056993299105453147776586298233972316541290060279460506041040540550971977455221169998499202795634665115189820063116230458128013 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanH0) + ((q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanP6) / (13 : Rat))) = N3.frac (485947613316748737218515899041370056993299105453147776586298233972316541290060279460506041040540550971977455221169998499202795634665115189820063116230458128013) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15555118127 : Int) * 1099511627776 - (31110236253 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G031082F04AtanUp - q11EdgeS002G031082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((485947613316748737218515899041370056993299105453147776586298233972316541290060279460506041040540550971977455221169998499202795634665115189820063116230458128013 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (485947613332373088712847440159434951128413902813419510290336414582366621872985265013298967969242683017810232536824932289465435782256832308094900984188440458893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanH0) + ((q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G031082F04AtanUp - q11EdgeS002G031082F04AtanDown)) = N3.frac (485947613332373088712847440159434951128413902813419510290336414582366621872985265013298967969242683017810232536824932289465435782256832308094900984188440458893) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G031082F04AtanSeries.lo = N3.frac (485947613316748737198826441802514664527925039857569553386205572881972527228592219961448252362144948668286714604293838026939750247690799224508297171441082386803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24d94cafa90b3b40
  have hBridge52 : q11EdgeS002G031082F04AtanSeries.hi = N3.frac (485947613332373088712847440159434951128413902813419510290336414582366621872985265013298967969242683017810232536824932289465435782256832308094900984188440458893) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b11cf194873fa91b
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (485947613316748737198826441802514664527925039857569553386205572881972527228592219961448252362144948668286714604293838026939750247690799224508297171441082386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (485947613316748737198826441802514664527925039857569553386205572881972527228592219961448252362144948668286714604293838026939750247690799224508297171441082386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanH0) - ((q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanP6) / (13 : Rat))) = q11EdgeS002G031082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (485947613332373088712847440159434951128413902813419510290336414582366621872985265013298967969242683017810232536824932289465435782256832308094900984188440458893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (485947613332373088712847440159434951128413902813419510290336414582366621872985265013298967969242683017810232536824932289465435782256832308094900984188440458893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanH0) + ((q11EdgeS002G031082F04AtanDown * q11EdgeS002G031082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G031082F04AtanUp - q11EdgeS002G031082F04AtanDown)) = q11EdgeS002G031082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8229e8855112e532 : q11EdgeS002G031082F04AtanShifted.lo = N3.frac (485947613316748737198826441802514664527925039857569553386205572881972527228592219961448252362144948668286714604293838026939750247690799224508297171441082386803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3f25882f4ef654c : q11EdgeS002G031082F04AtanShifted.hi = N3.frac (485947613332373088712847440159434951128413902813419510290336414582366621872985265013298967969242683017810232536824932289465435782256832308094900984188440458893) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F04AtanShifted_exact : atanS q11EdgeS002G031082F04AtanReduced = q11EdgeS002G031082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G031082F04AtanReduced q11EdgeS002G031082F04AtanRatio q11EdgeS002G031082F04AtanIndex q11EdgeS002G031082F04AtanSeries q11EdgeS002G031082F04AtanShifted
    q11EdgeS002G031082F04AtanIndex_exact q11EdgeS002G031082F04AtanRatio_exact q11EdgeS002G031082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F04AtanSeries.lo = N3.frac (485947613316748737198826441802514664527925039857569553386205572881972527228592219961448252362144948668286714604293838026939750247690799224508297171441082386803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24d94cafa90b3b40
  have hBridge5 : q11EdgeS002G031082F04AtanSeries.hi = N3.frac (485947613332373088712847440159434951128413902813419510290336414582366621872985265013298967969242683017810232536824932289465435782256832308094900984188440458893) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b11cf194873fa91b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (485947613316748737198826441802514664527925039857569553386205572881972527228592219961448252362144948668286714604293838026939750247690799224508297171441082386803 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (485947613316748737198826441802514664527925039857569553386205572881972527228592219961448252362144948668286714604293838026939750247690799224508297171441082386803 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G031082F04AtanSeries.lo) = N3.frac (485947613316748737198826441802514664527925039857569553386205572881972527228592219961448252362144948668286714604293838026939750247690799224508297171441082386803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (485947613332373088712847440159434951128413902813419510290336414582366621872985265013298967969242683017810232536824932289465435782256832308094900984188440458893 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (485947613332373088712847440159434951128413902813419510290336414582366621872985265013298967969242683017810232536824932289465435782256832308094900984188440458893 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G031082F04AtanSeries.hi) = N3.frac (485947613332373088712847440159434951128413902813419510290336414582366621872985265013298967969242683017810232536824932289465435782256832308094900984188440458893) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G031082F04AtanShifted.lo = N3.frac (485947613316748737198826441802514664527925039857569553386205572881972527228592219961448252362144948668286714604293838026939750247690799224508297171441082386803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8229e8855112e532
  have hBridge17 : q11EdgeS002G031082F04AtanShifted.hi = N3.frac (485947613332373088712847440159434951128413902813419510290336414582366621872985265013298967969242683017810232536824932289465435782256832308094900984188440458893) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3f25882f4ef654c
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (485947613316748737198826441802514664527925039857569553386205572881972527228592219961448252362144948668286714604293838026939750247690799224508297171441082386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (485947613316748737198826441802514664527925039857569553386205572881972527228592219961448252362144948668286714604293838026939750247690799224508297171441082386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G031082F04AtanSeries.lo) = q11EdgeS002G031082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (485947613332373088712847440159434951128413902813419510290336414582366621872985265013298967969242683017810232536824932289465435782256832308094900984188440458893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (485947613332373088712847440159434951128413902813419510290336414582366621872985265013298967969242683017810232536824932289465435782256832308094900984188440458893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G031082F04AtanSeries.hi) = q11EdgeS002G031082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G031082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8a11281ff86145e9 : q11EdgeS002G031082F04AtanPositive.lo = N3.frac (505428462140042161920373129437533412432303204637514882895203409573214557337881532914347172187021862978542421769340989160829790276969759042449820495615610488408303646364312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6515d81b520f7dc6 : q11EdgeS002G031082F04AtanPositive.hi = N3.frac (505428462140340172776999960093190313613699687042306827199387648977767726656642238272564598957982878788587798459944389284076538354950791172114739255678663859414217047567326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082F04AtanPositive_exact : atanP q11EdgeS002G031082F04AtanMagnitude = q11EdgeS002G031082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G031082F04AtanMagnitude q11EdgeS002G031082F04AtanReduced q11EdgeS002G031082F04AtanShifted q11EdgeS002G031082F04AtanPositive
    q11EdgeS002G031082F04AtanReduced_exact q11EdgeS002G031082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F04AtanMagnitude = N3.frac (55506946664945913869) (1570546578000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt7 : (1 : Int) * 1570546578000000000 < (55506946664945913869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53936400086945913868 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G031082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G031082F04AtanShifted.lo = N3.frac (485947613316748737198826441802514664527925039857569553386205572881972527228592219961448252362144948668286714604293838026939750247690799224508297171441082386803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8229e8855112e532
  have hBridge24 : q11EdgeS002G031082F04AtanShifted.hi = N3.frac (485947613332373088712847440159434951128413902813419510290336414582366621872985265013298967969242683017810232536824932289465435782256832308094900984188440458893) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3f25882f4ef654c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (485947613332373088712847440159434951128413902813419510290336414582366621872985265013298967969242683017810232536824932289465435782256832308094900984188440458893 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (505428462140042161920373129437533412432303204637514882895203409573214557337881532914347172187021862978542421769340989160829790276969759042449820495615610488408303646364312423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082F04AtanShifted.hi) = N3.frac (505428462140042161920373129437533412432303204637514882895203409573214557337881532914347172187021862978542421769340989160829790276969759042449820495615610488408303646364312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (485947613316748737198826441802514664527925039857569553386205572881972527228592219961448252362144948668286714604293838026939750247690799224508297171441082386803 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (505428462140340172776999960093190313613699687042306827199387648977767726656642238272564598957982878788587798459944389284076538354950791172114739255678663859414217047567326361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082F04AtanShifted.lo) = N3.frac (505428462140340172776999960093190313613699687042306827199387648977767726656642238272564598957982878788587798459944389284076538354950791172114739255678663859414217047567326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G031082F04AtanPositive.lo = N3.frac (505428462140042161920373129437533412432303204637514882895203409573214557337881532914347172187021862978542421769340989160829790276969759042449820495615610488408303646364312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a11281ff86145e9
  have hBridge46 : q11EdgeS002G031082F04AtanPositive.hi = N3.frac (505428462140340172776999960093190313613699687042306827199387648977767726656642238272564598957982878788587798459944389284076538354950791172114739255678663859414217047567326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6515d81b520f7dc6
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (505428462140042161920373129437533412432303204637514882895203409573214557337881532914347172187021862978542421769340989160829790276969759042449820495615610488408303646364312423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (505428462140042161920373129437533412432303204637514882895203409573214557337881532914347172187021862978542421769340989160829790276969759042449820495615610488408303646364312423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082F04AtanShifted.hi) = q11EdgeS002G031082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (505428462140340172776999960093190313613699687042306827199387648977767726656642238272564598957982878788587798459944389284076538354950791172114739255678663859414217047567326361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (505428462140340172776999960093190313613699687042306827199387648977767726656642238272564598957982878788587798459944389284076538354950791172114739255678663859414217047567326361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082F04AtanShifted.lo) = q11EdgeS002G031082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G031082F04AtanValue_exact : atanI q11EdgeS002G031082F04AtanArgument = q11EdgeS002G031082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G031082F04AtanArgument q11EdgeS002G031082F04AtanMagnitude q11EdgeS002G031082F04AtanPositive q11EdgeS002G031082F04AtanValue
    q11EdgeS002G031082F04AtanMagnitude_exact q11EdgeS002G031082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F04AtanArgument = N3.frac (55506946664945913869) (1570546578000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt7 : (0 : Int) * 1570546578000000000 ≤ (55506946664945913869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55506946664945913869 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G031082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082F04AtanPositive.lo = N3.frac (505428462140042161920373129437533412432303204637514882895203409573214557337881532914347172187021862978542421769340989160829790276969759042449820495615610488408303646364312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a11281ff86145e9
  have hBridge10 : q11EdgeS002G031082F04AtanPositive.hi = N3.frac (505428462140340172776999960093190313613699687042306827199387648977767726656642238272564598957982878788587798459944389284076538354950791172114739255678663859414217047567326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6515d81b520f7dc6
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1696006888059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (505428462140042161920373129437533412432303204637514882895203409573214557337881532914347172187021862978542421769340989160829790276969759042449820495615610488408303646364312423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 138811934392002670351593526030757732921906805652778809942153772955493077833565755882005552260251571818830013586279926042881514885196007839852872864707803128901416527748661248 rfl
  have hInt13 : (505428462140042161920373129437533412432303204637514882895203409573214557337881532914347172187021862978542421769340989160829790276969759042449820495615610488408303646364312423 : Int) * 1099511627776 < ((1696006888059 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 188854465458401130836726762621684942214979063156131975485123692990929915186542167061809783981571434311973743494888837065141132495047120004785312746988734471098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G031082F04AtanPositive.lo) = N3.frac (1696006888059) 1099511627776 := root129_rdn_cert (1696006888059 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1696006888061 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (505428462140340172776999960093190313613699687042306827199387648977767726656642238272564598957982878788587798459944389284076538354950791172114739255678663859414217047567326361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 138811936606285599960489997903538875518354561349412780019612490619394248253025919607616237159891903196458649656382160254382888045383603314942079604487151807319828135344603135 rfl
  have hInt17 : (505428462140340172776999960093190313613699687042306827199387648977767726656642238272564598957982878788587798459944389284076538354950791172114739255678663859414217047567326361 : Int) * 1099511627776 ≤ (1696006888061 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 188854463244118201227830290748903799618531307459498005407664975327028744767082003336199099081931102934345107424786602853639759334859524529696106007209385792680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G031082F04AtanPositive.hi) = N3.frac (1696006888061) 1099511627776 := root129_rup_cert (1696006888061 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G031082F04AtanValue.lo = N3.frac (1696006888059) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G031082F04AtanValue.hi = N3.frac (1696006888061) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696006888059 : Int) * 1099511627776 = (1696006888059 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G031082F04AtanPositive.lo) = q11EdgeS002G031082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696006888061 : Int) * 1099511627776 = (1696006888061 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G031082F04AtanPositive.hi) = q11EdgeS002G031082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G031082F04 : EV := ⟨⟨((3687329057267 : Rat) / 549755813888), ((7374658114801 : Rat) / 1099511627776)⟩, ⟨((4244432121703 : Rat) / 2199023255552), ((1061108030445 : Rat) / 549755813888)⟩, ⟨((1696006888059 : Rat) / 1099511627776), ((1696006888061 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G031082F04AtU_exact : edge q11EdgeS002G031082F04U q11EdgeS002G031082Y = q11EdgeS002G031082F04 := by
  refine q11Edge082_exact q11EdgeS002G031082F04U q11EdgeS002G031082Y q11EdgeS002G031082F04LogArgument q11EdgeS002G031082F04AtanArgument q11EdgeS002G031082F04LogValue q11EdgeS002G031082F04AtanValue q11EdgeS002G031082F04
    q11EdgeS002G031082F04LogArgument_exact q11EdgeS002G031082F04AtanArgument_exact q11EdgeS002G031082F04LogValue_exact q11EdgeS002G031082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082F04U = N3.frac (55506946664945913869) (8058795039989405000) := rfl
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
  have hInt18 : (0 : Int) * 8058795039989405000 ≤ (55506946664945913869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55506946664945913869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G031082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1611759007997881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1611759007997880 rfl
  have hInt22 : (0 : Int) * 1611759007997881 ≤ (314109315600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314109315600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G031082F04LogValue.lo = N3.frac (4244432121703) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G031082F04LogValue.hi = N3.frac (1061108030445) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4244432121703 : Int) * (2199023255552 : Int) = (4244432121703 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F04LogValue.lo) = N3.frac (4244432121703) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1061108030445 : Int) * (549755813888 : Int) = (1061108030445 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F04LogValue.hi) = N3.frac (1061108030445) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G031082F04AtanValue.lo = N3.frac (1696006888059) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G031082F04AtanValue.hi = N3.frac (1696006888061) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4244432121703 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2045408866151 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F04LogValue.lo) - (1 : Rat)) = N3.frac (2045408866151) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (55506946664945913869 : Int) * (2045408866151 : Int) * (17721477704663811410687426560000 : Int) = (113534400841451052584531795548219 : Int) * 8058795039989405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F04LogValue.lo) - (1 : Rat))) = N3.frac (113534400841451052584531795548219) (17721477704663811410687426560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (314109315600000 : Int) * (1696006888059 : Int) * (13844904456768602664599552 : Int) = (4161965334852330487659375 : Int) * 1611759007997881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G031082Y * q11EdgeS002G031082F04AtanValue.lo) = N3.frac (4161965334852330487659375) (13844904456768602664599552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((113534400841451052584531795548219 : Int) * 13844904456768602664599552 + (4161965334852330487659375 : Int) * 17721477704663811410687426560000) * (17721477704663811410687426560000 : Int) = (118861716470062035608735795548219 : Int) * 17721477704663811410687426560000 * 13844904456768602664599552 := rfl
  have hBridge57 : ((q11EdgeS002G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F04AtanValue.lo)) = N3.frac (118861716470062035608735795548219) (17721477704663811410687426560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1061108030445 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (511352216557 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F04LogValue.hi) - (1 : Rat)) = N3.frac (511352216557) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4430369426165952852671856640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (55506946664945913869 : Int) * (511352216557 : Int) * (4430369426165952852671856640000 : Int) = (28383600211431271869433157729033 : Int) * 8058795039989405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F04LogValue.hi) - (1 : Rat))) = N3.frac (28383600211431271869433157729033) (4430369426165952852671856640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (314109315600000 : Int) * (1696006888061 : Int) * (13844904456768602664599552 : Int) = (4161965334857238445715625 : Int) * 1611759007997881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G031082Y * q11EdgeS002G031082F04AtanValue.hi) = N3.frac (4161965334857238445715625) (13844904456768602664599552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4430369426165952852671856640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4430369426165952852671856640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((28383600211431271869433157729033 : Int) * 13844904456768602664599552 + (4161965334857238445715625 : Int) * 4430369426165952852671856640000) * (4430369426165952852671856640000 : Int) = (29715429118585588172062157729033 : Int) * 4430369426165952852671856640000 * 13844904456768602664599552 := rfl
  have hBridge77 : ((q11EdgeS002G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F04AtanValue.hi)) = N3.frac (29715429118585588172062157729033) (4430369426165952852671856640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17721477704663811410687426560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7374658114534 : Int) * 17721477704663811410687426560000 ≤ (118861716470062035608735795548219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14955987578877716950413364690944 rfl
  have hInt80 : (118861716470062035608735795548219 : Int) * 1099511627776 < ((7374658114534 : Int)+1) * 17721477704663811410687426560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2765490125786094460274061869055 rfl
  have hBridge81 : (rdn ((q11EdgeS002G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F04AtanValue.lo))) = N3.frac (7374658114534) 1099511627776 := root129_rdn_cert (7374658114534 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4430369426165952852671856640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7374658114801 : Int)-1) * 4430369426165952852671856640000 < (29715429118585588172062157729033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1825329407718979541671092420607 rfl
  have hInt84 : (29715429118585588172062157729033 : Int) * 1099511627776 ≤ (7374658114801 : Int) * 4430369426165952852671856640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2605040018446973311000764219392 rfl
  have hBridge85 : (rup ((q11EdgeS002G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F04AtanValue.hi))) = N3.frac (7374658114801) 1099511627776 := root129_rup_cert (7374658114801 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G031082F04.g.lo = N3.frac (3687329057267) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7374658114534 : Int) * 549755813888 = (3687329057267 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F04AtanValue.lo))) = q11EdgeS002G031082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G031082F04.g.hi = N3.frac (7374658114801) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7374658114801 : Int) * 1099511627776 = (7374658114801 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082F04AtanValue.hi))) = q11EdgeS002G031082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G031082F04.l.lo = N3.frac (4244432121703) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4244432121703 : Int) * 2199023255552 = (4244432121703 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F04LogValue.lo) = q11EdgeS002G031082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G031082F04.l.hi = N3.frac (1061108030445) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1061108030445 : Int) * 549755813888 = (1061108030445 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082F04LogValue.hi) = q11EdgeS002G031082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G031082F04.a.lo = N3.frac (1696006888059) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1696006888059 : Int) * 1099511627776 = (1696006888059 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G031082F04AtanValue.lo = q11EdgeS002G031082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G031082F04.a.hi = N3.frac (1696006888061) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1696006888061 : Int) * 1099511627776 = (1696006888061 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G031082F04AtanValue.hi = q11EdgeS002G031082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G031082F04_exact : edge (q11EdgeS002G031082X + frequencyEdge 4) q11EdgeS002G031082Y = q11EdgeS002G031082F04 := by
  rw [q11EdgeS002G031082F04U_exact]
  exact q11EdgeS002G031082F04AtU_exact

end Li2Lean.P0.Q11Data
end
