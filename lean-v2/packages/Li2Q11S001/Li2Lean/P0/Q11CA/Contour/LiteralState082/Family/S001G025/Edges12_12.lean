/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G025.Coordinates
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
def q11EdgeS001G025082F03U : Rat := ((7393585771230967748829 : Rat) / 1253160120374639605000)
def q11EdgeS001G025082F03LogArgument : Rat := ((54685825540619833604382963725317136030871241 : Rat) / 1570410287297381224857460033634556025000000)
def q11EdgeS001G025082F03AtanArgument : Rat := ((7393585771230967748829 : Rat) / 143927009525000000000)
theorem q11EdgeS001G025082F03U_exact : q11EdgeS001G025082X + frequencyEdge 3 = q11EdgeS001G025082F03U := by
  have hBridge1 : q11EdgeS001G025082X = N3.frac (3007525349919729131329) (1253160120374639605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007525349919729131329 : Int) * 2 + (7 : Int) * 1253160120374639605000) * (1253160120374639605000 : Int) = (7393585771230967748829 : Int) * 1253160120374639605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G025082X + frequencyEdge 3) = N3.frac (7393585771230967748829) (1253160120374639605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G025082F03U = N3.frac (7393585771230967748829) (1253160120374639605000) := rfl
  have hInt9 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7393585771230967748829 : Int) * 1253160120374639605000 = (7393585771230967748829 : Int) * 1253160120374639605000 := rfl
  have hBridge12 : (q11EdgeS001G025082X + frequencyEdge 3) = q11EdgeS001G025082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G025082F03LogArgument_exact : q11EdgeS001G025082F03U ^ 2 + q11EdgeS001G025082Y ^ 2 = q11EdgeS001G025082F03LogArgument := by
  have hBridge1 : q11EdgeS001G025082F03U = N3.frac (7393585771230967748829) (1253160120374639605000) := rfl
  have hInt2 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7393585771230967748829 : Int) * (7393585771230967748829 : Int) * (1570410287297381224857460033634556025000000 : Int) = (54665110556549024163657338725317136030871241 : Int) * 1253160120374639605000 * 1253160120374639605000 := rfl
  have hBridge6 : (q11EdgeS001G025082F03U * q11EdgeS001G025082F03U) = N3.frac (54665110556549024163657338725317136030871241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F03U ^ 2) = (q11EdgeS001G025082F03U * q11EdgeS001G025082F03U) := pow_two q11EdgeS001G025082F03U
  have hBridge8 : (q11EdgeS001G025082F03U ^ 2) = N3.frac (54665110556549024163657338725317136030871241) (1570410287297381224857460033634556025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt10 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28785401905000000 : Int) * (28785401905000000 : Int) * (62816411491895248994298401345382241 : Int) = (828599362832377629025000000000000 : Int) * 250632024074927921 * 250632024074927921 := rfl
  have hBridge14 : (q11EdgeS001G025082Y * q11EdgeS001G025082Y) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G025082Y ^ 2) = (q11EdgeS001G025082Y * q11EdgeS001G025082Y) := pow_two q11EdgeS001G025082Y
  have hBridge16 : (q11EdgeS001G025082Y ^ 2) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := hBridge15.trans hBridge14
  have hInt17 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((54665110556549024163657338725317136030871241 : Int) * 62816411491895248994298401345382241 + (828599362832377629025000000000000 : Int) * 1570410287297381224857460033634556025000000) * (1570410287297381224857460033634556025000000 : Int) = (54685825540619833604382963725317136030871241 : Int) * 1570410287297381224857460033634556025000000 * 62816411491895248994298401345382241 := rfl
  have hBridge21 : ((q11EdgeS001G025082F03U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = N3.frac (54685825540619833604382963725317136030871241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G025082F03LogArgument = N3.frac (54685825540619833604382963725317136030871241) (1570410287297381224857460033634556025000000) := rfl
  have hInt23 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54685825540619833604382963725317136030871241 : Int) * 1570410287297381224857460033634556025000000 = (54685825540619833604382963725317136030871241 : Int) * 1570410287297381224857460033634556025000000 := rfl
  have hBridge26 : ((q11EdgeS001G025082F03U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = q11EdgeS001G025082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G025082F03AtanArgument_exact : q11EdgeS001G025082F03U / q11EdgeS001G025082Y = q11EdgeS001G025082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G025082F03U = N3.frac (7393585771230967748829) (1253160120374639605000) := rfl
  have hBridge2 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28785401905000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7393585771230967748829 : Int) * 250632024074927921 * (143927009525000000000 : Int) = (7393585771230967748829 : Int) * 1253160120374639605000 * (28785401905000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G025082F03U / q11EdgeS001G025082Y) = N3.frac (7393585771230967748829) (143927009525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G025082F03AtanArgument = N3.frac (7393585771230967748829) (143927009525000000000) := rfl
  have hInt10 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7393585771230967748829 : Int) * 143927009525000000000 = (7393585771230967748829 : Int) * 143927009525000000000 := rfl
  have hBridge13 : (q11EdgeS001G025082F03U / q11EdgeS001G025082Y) = q11EdgeS001G025082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G025082F03LogK : Int := 5
def q11EdgeS001G025082F03LogDown : Rat := ((598248328227 : Rat) / 549755813888)
def q11EdgeS001G025082F03LogUp : Rat := ((1196496656455 : Rat) / 1099511627776)
def q11EdgeS001G025082F03LogY : Rat := ((48492514339 : Rat) / 1148004142115)
theorem q11EdgeS001G025082F03LogK_exact : logRed q11EdgeS001G025082F03LogArgument = q11EdgeS001G025082F03LogK := by
  have hBridge1 : q11EdgeS001G025082F03LogArgument = N3.frac (54685825540619833604382963725317136030871241) (1570410287297381224857460033634556025000000) := rfl
  have hInt2 : (1570410287297381224857460033634556025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-613117514813472474974784456984298081997639 : Int) * 54685825540619833604382963725317136030871241 + (21350367940272384167045761846837123624577235 : Int) * 1570410287297381224857460033634556025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G025082F03LogArgument.num = (54685825540619833604382963725317136030871241 : Int) ∧ q11EdgeS001G025082F03LogArgument.den = (1570410287297381224857460033634556025000000 : Nat) := N3.canonical hInt2 (-613117514813472474974784456984298081997639) (21350367940272384167045761846837123624577235) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54685825540619833604382963725317136030871241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54685825540619833604382963725317136030871241 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54685825540619833604382963725317136030871241 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570410287297381224857460033634556025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570410287297381224857460033634556025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570410287297381224857460033634556025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50253129193516199195438721076305792800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54685825540619833604382963725317136030871241 : Int) * 1 * (50253129193516199195438721076305792800000000 : Int) = (54685825540619833604382963725317136030871241 : Int) * 1570410287297381224857460033634556025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G025082F03LogArgument / pow2z (5 : Int)) = N3.frac (54685825540619833604382963725317136030871241) (50253129193516199195438721076305792800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50253129193516199195438721076305792800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50253129193516199195438721076305792799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54685825540619833604382963725317136030871241 : Int) * 3 ≤ (4 : Int) * 50253129193516199195438721076305792800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36955040152205295968605993129271763107386277 rfl
  have hBridge42 : (q11EdgeS001G025082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50253129193516199195438721076305792800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50253129193516199195438721076305792799999999 rfl
  have hInt45 : (2 : Int) * 50253129193516199195438721076305792800000000 ≤ (54685825540619833604382963725317136030871241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63551218234827102422271449023339822492613723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G025082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G025082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G025082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54685825540619833604382963725317136030871241 : Int) - (Nat.log2 1570410287297381224857460033634556025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G025082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G025082F03LogDown_exact : rdn (q11EdgeS001G025082F03LogArgument / pow2z q11EdgeS001G025082F03LogK) = q11EdgeS001G025082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G025082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G025082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F03LogArgument = N3.frac (54685825540619833604382963725317136030871241) (1570410287297381224857460033634556025000000) := rfl
  have hInt10 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50253129193516199195438721076305792800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54685825540619833604382963725317136030871241 : Int) * 1 * (50253129193516199195438721076305792800000000 : Int) = (54685825540619833604382963725317136030871241 : Int) * 1570410287297381224857460033634556025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F03LogArgument / pow2z q11EdgeS001G025082F03LogK) = N3.frac (54685825540619833604382963725317136030871241) (50253129193516199195438721076305792800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50253129193516199195438721076305792800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1196496656454 : Int) * 50253129193516199195438721076305792800000000 ≤ (54685825540619833604382963725317136030871241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48238581316702998260823891857951248175190016 rfl
  have hInt18 : (54685825540619833604382963725317136030871241 : Int) * 1099511627776 < ((1196496656454 : Int)+1) * 50253129193516199195438721076305792800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2014547876813200934614829218354544624809983 rfl
  have hBridge19 : (rdn (q11EdgeS001G025082F03LogArgument / pow2z q11EdgeS001G025082F03LogK)) = N3.frac (1196496656454) 1099511627776 := root129_rdn_cert (1196496656454 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082F03LogDown = N3.frac (598248328227) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196496656454 : Int) * 549755813888 = (598248328227 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G025082F03LogArgument / pow2z q11EdgeS001G025082F03LogK)) = q11EdgeS001G025082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082F03LogUp_exact : rup (q11EdgeS001G025082F03LogArgument / pow2z q11EdgeS001G025082F03LogK) = q11EdgeS001G025082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G025082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G025082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F03LogArgument = N3.frac (54685825540619833604382963725317136030871241) (1570410287297381224857460033634556025000000) := rfl
  have hInt10 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50253129193516199195438721076305792800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54685825540619833604382963725317136030871241 : Int) * 1 * (50253129193516199195438721076305792800000000 : Int) = (54685825540619833604382963725317136030871241 : Int) * 1570410287297381224857460033634556025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F03LogArgument / pow2z q11EdgeS001G025082F03LogK) = N3.frac (54685825540619833604382963725317136030871241) (50253129193516199195438721076305792800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50253129193516199195438721076305792800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1196496656455 : Int)-1) * 50253129193516199195438721076305792800000000 < (54685825540619833604382963725317136030871241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48238581316702998260823891857951248175190015 rfl
  have hInt18 : (54685825540619833604382963725317136030871241 : Int) * 1099511627776 ≤ (1196496656455 : Int) * 50253129193516199195438721076305792800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2014547876813200934614829218354544624809984 rfl
  have hBridge19 : (rup (q11EdgeS001G025082F03LogArgument / pow2z q11EdgeS001G025082F03LogK)) = N3.frac (1196496656455) 1099511627776 := root129_rup_cert (1196496656455 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082F03LogUp = N3.frac (1196496656455) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196496656455 : Int) * 1099511627776 = (1196496656455 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G025082F03LogArgument / pow2z q11EdgeS001G025082F03LogK)) = q11EdgeS001G025082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082F03LogY_exact : logCoordinate q11EdgeS001G025082F03LogDown = q11EdgeS001G025082F03LogY := by
  have hBridge1 : q11EdgeS001G025082F03LogDown = N3.frac (598248328227) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((598248328227 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (48492514339 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G025082F03LogDown - (1 : Rat)) = N3.frac (48492514339) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((598248328227 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1148004142115 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G025082F03LogDown + (1 : Rat)) = N3.frac (1148004142115) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48492514339 : Int) * 549755813888 * (1148004142115 : Int) = (48492514339 : Int) * 549755813888 * (1148004142115 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G025082F03LogDown - (1 : Rat)) / (q11EdgeS001G025082F03LogDown + (1 : Rat))) = N3.frac (48492514339) (1148004142115) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G025082F03LogDown = ((q11EdgeS001G025082F03LogDown - (1 : Rat)) / (q11EdgeS001G025082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G025082F03LogDown = N3.frac (48492514339) (1148004142115) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G025082F03LogY = N3.frac (48492514339) (1148004142115) := rfl
  have hInt23 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48492514339 : Int) * 1148004142115 = (48492514339 : Int) * 1148004142115 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G025082F03LogDown = q11EdgeS001G025082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G025082F03LogH0 : Rat := ((2756933468544438084722520520425247504342427146977202674280923263328031668493015123498785247408235757627448323583674791796188 : Rat) / 2755292975809976206383228336729241763895402350358078317663088868189382778880126983400754270008980958559521295513815986328125)
def q11EdgeS001G025082F03LogH1 : Rat := ((697629610198904697086297357223438394489619633653985005071073492220692170433667882554365224036651303 : Rat) / 2090647796117661275556652018855702105017188704224934787580912962967605135076351197108666613645703125)
def q11EdgeS001G025082F03LogH2 : Rat := ((317671225077945575005476307412092122193875484179485943114950045973281670368 : Rat) / 1586331561030000219478985305690579791468850518684999914130973577287198078125)
def q11EdgeS001G025082F03LogH3 : Rat := ((172191685513645360457965853946417977821009663524383 : Rat) / 1203668942321575091308349679806321747310962307133125)
def q11EdgeS001G025082F03LogH4 : Rat := ((14518212328967431368867764 : Rat) / 130473437521006514550649275)
def q11EdgeS001G025082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082F03LogP1 : Rat := ((2351523946918120606921 : Rat) / 1317913510313197116673225)
def q11EdgeS001G025082F03LogP2 : Rat := ((5529664872929376101824515109384985393100241 : Rat) / 1736896020666053522811471399431921713291431900625)
def q11EdgeS001G025082F03LogP3 : Rat := ((13003139367125374339484134699334599392400517382028899032711367961 : Rat) / 2289078731645021961730137526249032888122439420901875777966772838798265625)
def q11EdgeS001G025082F03LogP4 : Rat := ((30577193606909053151134372556241313981750465295635346993339801864983085090569474258081 : Rat) / 3016807786605571826200075063283841421381224681421262319741577147139401349316524093951899875390625)
def q11EdgeS001G025082F03LogP5 : Rat := ((71903002996198301081395495107655619253551627538787748054060519074228754908493855275260687466971213908778601 : Rat) / 3975891739985535651346649836550132415433481025047732060119897356694636044560067797115085526708486231687620917047353515625)
def q11EdgeS001G025082F03LogP6 : Rat := ((169081633400885680707731267486697959186061361087259346621257357848231549139983540980210464194326373492848448919443471879937297521 : Rat) / 5239881439669582468664760877197425786535938347382397519158023652859199670165676556120517314374449386161348020543887835436588542155415508056640625)
theorem q11EdgeS001G025082F03LogH6_exact : hsum (q11EdgeS001G025082F03LogY ^ 2) 6 0 = q11EdgeS001G025082F03LogH6 := by
  have hBridge1 : q11EdgeS001G025082F03LogY = N3.frac (48492514339) (1148004142115) := rfl
  have hInt2 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48492514339 : Int) * (48492514339 : Int) * (1317913510313197116673225 : Int) = (2351523946918120606921 : Int) * 1148004142115 * 1148004142115 := rfl
  have hBridge6 : (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) = N3.frac (2351523946918120606921) (1317913510313197116673225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F03LogY ^ 2) = (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) := pow_two q11EdgeS001G025082F03LogY
  have hBridge8 : (q11EdgeS001G025082F03LogY ^ 2) = N3.frac (2351523946918120606921) (1317913510313197116673225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G025082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G025082F03LogH5_exact : hsum (q11EdgeS001G025082F03LogY ^ 2) 5 1 = q11EdgeS001G025082F03LogH5 := by
  have hBridge1 : q11EdgeS001G025082F03LogY = N3.frac (48492514339) (1148004142115) := rfl
  have hInt2 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48492514339 : Int) * (48492514339 : Int) * (1317913510313197116673225 : Int) = (2351523946918120606921 : Int) * 1148004142115 * 1148004142115 := rfl
  have hBridge6 : (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) = N3.frac (2351523946918120606921) (1317913510313197116673225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F03LogY ^ 2) = (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) := pow_two q11EdgeS001G025082F03LogY
  have hBridge8 : (q11EdgeS001G025082F03LogY ^ 2) = N3.frac (2351523946918120606921) (1317913510313197116673225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2351523946918120606921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1317913510313197116673225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G025082F03LogY ^ 2) * q11EdgeS001G025082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082F03LogY ^ 2) * q11EdgeS001G025082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082F03LogY ^ 2) * q11EdgeS001G025082F03LogH6)) = q11EdgeS001G025082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F03LogY ^ 2) 5 0 q11EdgeS001G025082F03LogH6 q11EdgeS001G025082F03LogH5 q11EdgeS001G025082F03LogH6_exact hBridge32
theorem q11EdgeS001G025082F03LogH4_exact : hsum (q11EdgeS001G025082F03LogY ^ 2) 4 2 = q11EdgeS001G025082F03LogH4 := by
  have hBridge1 : q11EdgeS001G025082F03LogY = N3.frac (48492514339) (1148004142115) := rfl
  have hInt2 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48492514339 : Int) * (48492514339 : Int) * (1317913510313197116673225 : Int) = (2351523946918120606921 : Int) * 1148004142115 * 1148004142115 := rfl
  have hBridge6 : (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) = N3.frac (2351523946918120606921) (1317913510313197116673225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F03LogY ^ 2) = (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) := pow_two q11EdgeS001G025082F03LogY
  have hBridge8 : (q11EdgeS001G025082F03LogY ^ 2) = N3.frac (2351523946918120606921) (1317913510313197116673225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F03LogH4 = N3.frac (14518212328967431368867764) (130473437521006514550649275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14497048613445168283405475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2351523946918120606921 : Int) * (1 : Int) * (14497048613445168283405475 : Int) = (2351523946918120606921 : Int) * 1317913510313197116673225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G025082F03LogY ^ 2) * q11EdgeS001G025082F03LogH5) = N3.frac (2351523946918120606921) (14497048613445168283405475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14497048613445168283405475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130473437521006514550649275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14497048613445168283405475 + (2351523946918120606921 : Int) * 9) * (130473437521006514550649275 : Int) = (14518212328967431368867764 : Int) * 9 * 14497048613445168283405475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082F03LogY ^ 2) * q11EdgeS001G025082F03LogH5)) = N3.frac (14518212328967431368867764) (130473437521006514550649275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130473437521006514550649275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130473437521006514550649275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14518212328967431368867764 : Int) * 130473437521006514550649275 = (14518212328967431368867764 : Int) * 130473437521006514550649275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082F03LogY ^ 2) * q11EdgeS001G025082F03LogH5)) = q11EdgeS001G025082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F03LogY ^ 2) 4 1 q11EdgeS001G025082F03LogH5 q11EdgeS001G025082F03LogH4 q11EdgeS001G025082F03LogH5_exact hBridge32
theorem q11EdgeS001G025082F03LogH3_exact : hsum (q11EdgeS001G025082F03LogY ^ 2) 3 3 = q11EdgeS001G025082F03LogH3 := by
  have hBridge1 : q11EdgeS001G025082F03LogY = N3.frac (48492514339) (1148004142115) := rfl
  have hInt2 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48492514339 : Int) * (48492514339 : Int) * (1317913510313197116673225 : Int) = (2351523946918120606921 : Int) * 1148004142115 * 1148004142115 := rfl
  have hBridge6 : (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) = N3.frac (2351523946918120606921) (1317913510313197116673225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F03LogY ^ 2) = (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) := pow_two q11EdgeS001G025082F03LogY
  have hBridge8 : (q11EdgeS001G025082F03LogY ^ 2) = N3.frac (2351523946918120606921) (1317913510313197116673225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F03LogH3 = N3.frac (172191685513645360457965853946417977821009663524383) (1203668942321575091308349679806321747310962307133125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F03LogH4 = N3.frac (14518212328967431368867764) (130473437521006514550649275) := rfl
  have hInt19 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130473437521006514550649275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (171952706045939298758335668543760249615851758161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2351523946918120606921 : Int) * (14518212328967431368867764 : Int) * (171952706045939298758335668543760249615851758161875 : Int) = (34139923958008814232883628951104029308272194644 : Int) * 1317913510313197116673225 * 130473437521006514550649275 := rfl
  have hBridge23 : ((q11EdgeS001G025082F03LogY ^ 2) * q11EdgeS001G025082F03LogH4) = N3.frac (34139923958008814232883628951104029308272194644) (171952706045939298758335668543760249615851758161875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (171952706045939298758335668543760249615851758161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1203668942321575091308349679806321747310962307133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 171952706045939298758335668543760249615851758161875 + (34139923958008814232883628951104029308272194644 : Int) * 7) * (1203668942321575091308349679806321747310962307133125 : Int) = (172191685513645360457965853946417977821009663524383 : Int) * 7 * 171952706045939298758335668543760249615851758161875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082F03LogY ^ 2) * q11EdgeS001G025082F03LogH4)) = N3.frac (172191685513645360457965853946417977821009663524383) (1203668942321575091308349679806321747310962307133125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1203668942321575091308349679806321747310962307133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1203668942321575091308349679806321747310962307133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172191685513645360457965853946417977821009663524383 : Int) * 1203668942321575091308349679806321747310962307133125 = (172191685513645360457965853946417977821009663524383 : Int) * 1203668942321575091308349679806321747310962307133125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082F03LogY ^ 2) * q11EdgeS001G025082F03LogH4)) = q11EdgeS001G025082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F03LogY ^ 2) 3 2 q11EdgeS001G025082F03LogH4 q11EdgeS001G025082F03LogH3 q11EdgeS001G025082F03LogH4_exact hBridge32
theorem q11EdgeS001G025082F03LogH2_exact : hsum (q11EdgeS001G025082F03LogY ^ 2) 2 4 = q11EdgeS001G025082F03LogH2 := by
  have hBridge1 : q11EdgeS001G025082F03LogY = N3.frac (48492514339) (1148004142115) := rfl
  have hInt2 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48492514339 : Int) * (48492514339 : Int) * (1317913510313197116673225 : Int) = (2351523946918120606921 : Int) * 1148004142115 * 1148004142115 := rfl
  have hBridge6 : (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) = N3.frac (2351523946918120606921) (1317913510313197116673225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F03LogY ^ 2) = (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) := pow_two q11EdgeS001G025082F03LogY
  have hBridge8 : (q11EdgeS001G025082F03LogY ^ 2) = N3.frac (2351523946918120606921) (1317913510313197116673225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F03LogH2 = N3.frac (317671225077945575005476307412092122193875484179485943114950045973281670368) (1586331561030000219478985305690579791468850518684999914130973577287198078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F03LogH3 = N3.frac (172191685513645360457965853946417977821009663524383) (1203668942321575091308349679806321747310962307133125) := rfl
  have hInt19 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1203668942321575091308349679806321747310962307133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1586331561030000219478985305690579791468850518684999914130973577287198078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2351523946918120606921 : Int) * (172191685513645360457965853946417977821009663524383 : Int) * (1586331561030000219478985305690579791468850518684999914130973577287198078125 : Int) = (404912871945531109679246273976163900105380442485960288755330515842054743 : Int) * 1317913510313197116673225 * 1203668942321575091308349679806321747310962307133125 := rfl
  have hBridge23 : ((q11EdgeS001G025082F03LogY ^ 2) * q11EdgeS001G025082F03LogH3) = N3.frac (404912871945531109679246273976163900105380442485960288755330515842054743) (1586331561030000219478985305690579791468850518684999914130973577287198078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1586331561030000219478985305690579791468850518684999914130973577287198078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1586331561030000219478985305690579791468850518684999914130973577287198078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1586331561030000219478985305690579791468850518684999914130973577287198078125 + (404912871945531109679246273976163900105380442485960288755330515842054743 : Int) * 5) * (1586331561030000219478985305690579791468850518684999914130973577287198078125 : Int) = (317671225077945575005476307412092122193875484179485943114950045973281670368 : Int) * 5 * 1586331561030000219478985305690579791468850518684999914130973577287198078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082F03LogY ^ 2) * q11EdgeS001G025082F03LogH3)) = N3.frac (317671225077945575005476307412092122193875484179485943114950045973281670368) (1586331561030000219478985305690579791468850518684999914130973577287198078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1586331561030000219478985305690579791468850518684999914130973577287198078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1586331561030000219478985305690579791468850518684999914130973577287198078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (317671225077945575005476307412092122193875484179485943114950045973281670368 : Int) * 1586331561030000219478985305690579791468850518684999914130973577287198078125 = (317671225077945575005476307412092122193875484179485943114950045973281670368 : Int) * 1586331561030000219478985305690579791468850518684999914130973577287198078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082F03LogY ^ 2) * q11EdgeS001G025082F03LogH3)) = q11EdgeS001G025082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F03LogY ^ 2) 2 3 q11EdgeS001G025082F03LogH3 q11EdgeS001G025082F03LogH2 q11EdgeS001G025082F03LogH3_exact hBridge32
theorem q11EdgeS001G025082F03LogH1_exact : hsum (q11EdgeS001G025082F03LogY ^ 2) 1 5 = q11EdgeS001G025082F03LogH1 := by
  have hBridge1 : q11EdgeS001G025082F03LogY = N3.frac (48492514339) (1148004142115) := rfl
  have hInt2 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48492514339 : Int) * (48492514339 : Int) * (1317913510313197116673225 : Int) = (2351523946918120606921 : Int) * 1148004142115 * 1148004142115 := rfl
  have hBridge6 : (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) = N3.frac (2351523946918120606921) (1317913510313197116673225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F03LogY ^ 2) = (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) := pow_two q11EdgeS001G025082F03LogY
  have hBridge8 : (q11EdgeS001G025082F03LogY ^ 2) = N3.frac (2351523946918120606921) (1317913510313197116673225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F03LogH1 = N3.frac (697629610198904697086297357223438394489619633653985005071073492220692170433667882554365224036651303) (2090647796117661275556652018855702105017188704224934787580912962967605135076351197108666613645703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F03LogH2 = N3.frac (317671225077945575005476307412092122193875484179485943114950045973281670368) (1586331561030000219478985305690579791468850518684999914130973577287198078125) := rfl
  have hInt19 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1586331561030000219478985305690579791468850518684999914130973577287198078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2090647796117661275556652018855702105017188704224934787580912962967605135076351197108666613645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2351523946918120606921 : Int) * (317671225077945575005476307412092122193875484179485943114950045973281670368 : Int) * (2090647796117661275556652018855702105017188704224934787580912962967605135076351197108666613645703125 : Int) = (747011493017605234080017604871026150556732245673409210769171231490458741550816851476352821416928 : Int) * 1317913510313197116673225 * 1586331561030000219478985305690579791468850518684999914130973577287198078125 := rfl
  have hBridge23 : ((q11EdgeS001G025082F03LogY ^ 2) * q11EdgeS001G025082F03LogH2) = N3.frac (747011493017605234080017604871026150556732245673409210769171231490458741550816851476352821416928) (2090647796117661275556652018855702105017188704224934787580912962967605135076351197108666613645703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2090647796117661275556652018855702105017188704224934787580912962967605135076351197108666613645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2090647796117661275556652018855702105017188704224934787580912962967605135076351197108666613645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2090647796117661275556652018855702105017188704224934787580912962967605135076351197108666613645703125 + (747011493017605234080017604871026150556732245673409210769171231490458741550816851476352821416928 : Int) * 3) * (2090647796117661275556652018855702105017188704224934787580912962967605135076351197108666613645703125 : Int) = (697629610198904697086297357223438394489619633653985005071073492220692170433667882554365224036651303 : Int) * 3 * 2090647796117661275556652018855702105017188704224934787580912962967605135076351197108666613645703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082F03LogY ^ 2) * q11EdgeS001G025082F03LogH2)) = N3.frac (697629610198904697086297357223438394489619633653985005071073492220692170433667882554365224036651303) (2090647796117661275556652018855702105017188704224934787580912962967605135076351197108666613645703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2090647796117661275556652018855702105017188704224934787580912962967605135076351197108666613645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2090647796117661275556652018855702105017188704224934787580912962967605135076351197108666613645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (697629610198904697086297357223438394489619633653985005071073492220692170433667882554365224036651303 : Int) * 2090647796117661275556652018855702105017188704224934787580912962967605135076351197108666613645703125 = (697629610198904697086297357223438394489619633653985005071073492220692170433667882554365224036651303 : Int) * 2090647796117661275556652018855702105017188704224934787580912962967605135076351197108666613645703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082F03LogY ^ 2) * q11EdgeS001G025082F03LogH2)) = q11EdgeS001G025082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F03LogY ^ 2) 1 4 q11EdgeS001G025082F03LogH2 q11EdgeS001G025082F03LogH1 q11EdgeS001G025082F03LogH2_exact hBridge32
theorem q11EdgeS001G025082F03LogH0_exact : hsum (q11EdgeS001G025082F03LogY ^ 2) 0 6 = q11EdgeS001G025082F03LogH0 := by
  have hBridge1 : q11EdgeS001G025082F03LogY = N3.frac (48492514339) (1148004142115) := rfl
  have hInt2 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48492514339 : Int) * (48492514339 : Int) * (1317913510313197116673225 : Int) = (2351523946918120606921 : Int) * 1148004142115 * 1148004142115 := rfl
  have hBridge6 : (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) = N3.frac (2351523946918120606921) (1317913510313197116673225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F03LogY ^ 2) = (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) := pow_two q11EdgeS001G025082F03LogY
  have hBridge8 : (q11EdgeS001G025082F03LogY ^ 2) = N3.frac (2351523946918120606921) (1317913510313197116673225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F03LogH0 = N3.frac (2756933468544438084722520520425247504342427146977202674280923263328031668493015123498785247408235757627448323583674791796188) (2755292975809976206383228336729241763895402350358078317663088868189382778880126983400754270008980958559521295513815986328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F03LogH1 = N3.frac (697629610198904697086297357223438394489619633653985005071073492220692170433667882554365224036651303) (2090647796117661275556652018855702105017188704224934787580912962967605135076351197108666613645703125) := rfl
  have hInt19 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2090647796117661275556652018855702105017188704224934787580912962967605135076351197108666613645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2755292975809976206383228336729241763895402350358078317663088868189382778880126983400754270008980958559521295513815986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2351523946918120606921 : Int) * (697629610198904697086297357223438394489619633653985005071073492220692170433667882554365224036651303 : Int) * (2755292975809976206383228336729241763895402350358078317663088868189382778880126983400754270008980958559521295513815986328125 : Int) = (1640492734461878339292183696005740447024796619124356617834395138648889612888140098030977399254799067927028069858805468063 : Int) * 1317913510313197116673225 * 2090647796117661275556652018855702105017188704224934787580912962967605135076351197108666613645703125 := rfl
  have hBridge23 : ((q11EdgeS001G025082F03LogY ^ 2) * q11EdgeS001G025082F03LogH1) = N3.frac (1640492734461878339292183696005740447024796619124356617834395138648889612888140098030977399254799067927028069858805468063) (2755292975809976206383228336729241763895402350358078317663088868189382778880126983400754270008980958559521295513815986328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2755292975809976206383228336729241763895402350358078317663088868189382778880126983400754270008980958559521295513815986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2755292975809976206383228336729241763895402350358078317663088868189382778880126983400754270008980958559521295513815986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2755292975809976206383228336729241763895402350358078317663088868189382778880126983400754270008980958559521295513815986328125 + (1640492734461878339292183696005740447024796619124356617834395138648889612888140098030977399254799067927028069858805468063 : Int) * 1) * (2755292975809976206383228336729241763895402350358078317663088868189382778880126983400754270008980958559521295513815986328125 : Int) = (2756933468544438084722520520425247504342427146977202674280923263328031668493015123498785247408235757627448323583674791796188 : Int) * 1 * 2755292975809976206383228336729241763895402350358078317663088868189382778880126983400754270008980958559521295513815986328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082F03LogY ^ 2) * q11EdgeS001G025082F03LogH1)) = N3.frac (2756933468544438084722520520425247504342427146977202674280923263328031668493015123498785247408235757627448323583674791796188) (2755292975809976206383228336729241763895402350358078317663088868189382778880126983400754270008980958559521295513815986328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2755292975809976206383228336729241763895402350358078317663088868189382778880126983400754270008980958559521295513815986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2755292975809976206383228336729241763895402350358078317663088868189382778880126983400754270008980958559521295513815986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2756933468544438084722520520425247504342427146977202674280923263328031668493015123498785247408235757627448323583674791796188 : Int) * 2755292975809976206383228336729241763895402350358078317663088868189382778880126983400754270008980958559521295513815986328125 = (2756933468544438084722520520425247504342427146977202674280923263328031668493015123498785247408235757627448323583674791796188 : Int) * 2755292975809976206383228336729241763895402350358078317663088868189382778880126983400754270008980958559521295513815986328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082F03LogY ^ 2) * q11EdgeS001G025082F03LogH1)) = q11EdgeS001G025082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F03LogY ^ 2) 0 5 q11EdgeS001G025082F03LogH1 q11EdgeS001G025082F03LogH0 q11EdgeS001G025082F03LogH1_exact hBridge32
theorem q11EdgeS001G025082F03LogP0_exact : (q11EdgeS001G025082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G025082F03LogP0 := by
  have hBridge1 : q11EdgeS001G025082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G025082F03LogP1_exact : (q11EdgeS001G025082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G025082F03LogP1 := by
  have hBridge1 : q11EdgeS001G025082F03LogP1 = N3.frac (2351523946918120606921) (1317913510313197116673225) := rfl
  have hBridge2 : q11EdgeS001G025082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082F03LogY = N3.frac (48492514339) (1148004142115) := rfl
  have hInt4 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48492514339 : Int) * (48492514339 : Int) * (1317913510313197116673225 : Int) = (2351523946918120606921 : Int) * 1148004142115 * 1148004142115 := rfl
  have hBridge8 : (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) = N3.frac (2351523946918120606921) (1317913510313197116673225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F03LogY ^ 2) = (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) := pow_two q11EdgeS001G025082F03LogY
  have hBridge10 : (q11EdgeS001G025082F03LogY ^ 2) = N3.frac (2351523946918120606921) (1317913510313197116673225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2351523946918120606921 : Int) * (1317913510313197116673225 : Int) = (2351523946918120606921 : Int) * 1 * 1317913510313197116673225 := rfl
  have hBridge15 : (q11EdgeS001G025082F03LogP0 * (q11EdgeS001G025082F03LogY ^ 2)) = N3.frac (2351523946918120606921) (1317913510313197116673225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2351523946918120606921 : Int) * 1317913510313197116673225 = (2351523946918120606921 : Int) * 1317913510313197116673225 := rfl
  have hBridge19 : (q11EdgeS001G025082F03LogP0 * (q11EdgeS001G025082F03LogY ^ 2)) = q11EdgeS001G025082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F03LogY ^ 2) 0 q11EdgeS001G025082F03LogP0 q11EdgeS001G025082F03LogP1 q11EdgeS001G025082F03LogP0_exact hBridge19
theorem q11EdgeS001G025082F03LogP2_exact : (q11EdgeS001G025082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G025082F03LogP2 := by
  have hBridge1 : q11EdgeS001G025082F03LogP2 = N3.frac (5529664872929376101824515109384985393100241) (1736896020666053522811471399431921713291431900625) := rfl
  have hBridge2 : q11EdgeS001G025082F03LogP1 = N3.frac (2351523946918120606921) (1317913510313197116673225) := rfl
  have hBridge3 : q11EdgeS001G025082F03LogY = N3.frac (48492514339) (1148004142115) := rfl
  have hInt4 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48492514339 : Int) * (48492514339 : Int) * (1317913510313197116673225 : Int) = (2351523946918120606921 : Int) * 1148004142115 * 1148004142115 := rfl
  have hBridge8 : (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) = N3.frac (2351523946918120606921) (1317913510313197116673225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F03LogY ^ 2) = (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) := pow_two q11EdgeS001G025082F03LogY
  have hBridge10 : (q11EdgeS001G025082F03LogY ^ 2) = N3.frac (2351523946918120606921) (1317913510313197116673225) := hBridge9.trans hBridge8
  have hInt11 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1736896020666053522811471399431921713291431900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2351523946918120606921 : Int) * (2351523946918120606921 : Int) * (1736896020666053522811471399431921713291431900625 : Int) = (5529664872929376101824515109384985393100241 : Int) * 1317913510313197116673225 * 1317913510313197116673225 := rfl
  have hBridge15 : (q11EdgeS001G025082F03LogP1 * (q11EdgeS001G025082F03LogY ^ 2)) = N3.frac (5529664872929376101824515109384985393100241) (1736896020666053522811471399431921713291431900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1736896020666053522811471399431921713291431900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1736896020666053522811471399431921713291431900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5529664872929376101824515109384985393100241 : Int) * 1736896020666053522811471399431921713291431900625 = (5529664872929376101824515109384985393100241 : Int) * 1736896020666053522811471399431921713291431900625 := rfl
  have hBridge19 : (q11EdgeS001G025082F03LogP1 * (q11EdgeS001G025082F03LogY ^ 2)) = q11EdgeS001G025082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F03LogY ^ 2) 1 q11EdgeS001G025082F03LogP1 q11EdgeS001G025082F03LogP2 q11EdgeS001G025082F03LogP1_exact hBridge19
theorem q11EdgeS001G025082F03LogP3_exact : (q11EdgeS001G025082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G025082F03LogP3 := by
  have hBridge1 : q11EdgeS001G025082F03LogP3 = N3.frac (13003139367125374339484134699334599392400517382028899032711367961) (2289078731645021961730137526249032888122439420901875777966772838798265625) := rfl
  have hBridge2 : q11EdgeS001G025082F03LogP2 = N3.frac (5529664872929376101824515109384985393100241) (1736896020666053522811471399431921713291431900625) := rfl
  have hBridge3 : q11EdgeS001G025082F03LogY = N3.frac (48492514339) (1148004142115) := rfl
  have hInt4 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48492514339 : Int) * (48492514339 : Int) * (1317913510313197116673225 : Int) = (2351523946918120606921 : Int) * 1148004142115 * 1148004142115 := rfl
  have hBridge8 : (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) = N3.frac (2351523946918120606921) (1317913510313197116673225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F03LogY ^ 2) = (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) := pow_two q11EdgeS001G025082F03LogY
  have hBridge10 : (q11EdgeS001G025082F03LogY ^ 2) = N3.frac (2351523946918120606921) (1317913510313197116673225) := hBridge9.trans hBridge8
  have hInt11 : (1736896020666053522811471399431921713291431900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2289078731645021961730137526249032888122439420901875777966772838798265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5529664872929376101824515109384985393100241 : Int) * (2351523946918120606921 : Int) * (2289078731645021961730137526249032888122439420901875777966772838798265625 : Int) = (13003139367125374339484134699334599392400517382028899032711367961 : Int) * 1736896020666053522811471399431921713291431900625 * 1317913510313197116673225 := rfl
  have hBridge15 : (q11EdgeS001G025082F03LogP2 * (q11EdgeS001G025082F03LogY ^ 2)) = N3.frac (13003139367125374339484134699334599392400517382028899032711367961) (2289078731645021961730137526249032888122439420901875777966772838798265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2289078731645021961730137526249032888122439420901875777966772838798265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2289078731645021961730137526249032888122439420901875777966772838798265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13003139367125374339484134699334599392400517382028899032711367961 : Int) * 2289078731645021961730137526249032888122439420901875777966772838798265625 = (13003139367125374339484134699334599392400517382028899032711367961 : Int) * 2289078731645021961730137526249032888122439420901875777966772838798265625 := rfl
  have hBridge19 : (q11EdgeS001G025082F03LogP2 * (q11EdgeS001G025082F03LogY ^ 2)) = q11EdgeS001G025082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F03LogY ^ 2) 2 q11EdgeS001G025082F03LogP2 q11EdgeS001G025082F03LogP3 q11EdgeS001G025082F03LogP2_exact hBridge19
theorem q11EdgeS001G025082F03LogP4_exact : (q11EdgeS001G025082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G025082F03LogP4 := by
  have hBridge1 : q11EdgeS001G025082F03LogP4 = N3.frac (30577193606909053151134372556241313981750465295635346993339801864983085090569474258081) (3016807786605571826200075063283841421381224681421262319741577147139401349316524093951899875390625) := rfl
  have hBridge2 : q11EdgeS001G025082F03LogP3 = N3.frac (13003139367125374339484134699334599392400517382028899032711367961) (2289078731645021961730137526249032888122439420901875777966772838798265625) := rfl
  have hBridge3 : q11EdgeS001G025082F03LogY = N3.frac (48492514339) (1148004142115) := rfl
  have hInt4 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48492514339 : Int) * (48492514339 : Int) * (1317913510313197116673225 : Int) = (2351523946918120606921 : Int) * 1148004142115 * 1148004142115 := rfl
  have hBridge8 : (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) = N3.frac (2351523946918120606921) (1317913510313197116673225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F03LogY ^ 2) = (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) := pow_two q11EdgeS001G025082F03LogY
  have hBridge10 : (q11EdgeS001G025082F03LogY ^ 2) = N3.frac (2351523946918120606921) (1317913510313197116673225) := hBridge9.trans hBridge8
  have hInt11 : (2289078731645021961730137526249032888122439420901875777966772838798265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3016807786605571826200075063283841421381224681421262319741577147139401349316524093951899875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13003139367125374339484134699334599392400517382028899032711367961 : Int) * (2351523946918120606921 : Int) * (3016807786605571826200075063283841421381224681421262319741577147139401349316524093951899875390625 : Int) = (30577193606909053151134372556241313981750465295635346993339801864983085090569474258081 : Int) * 2289078731645021961730137526249032888122439420901875777966772838798265625 * 1317913510313197116673225 := rfl
  have hBridge15 : (q11EdgeS001G025082F03LogP3 * (q11EdgeS001G025082F03LogY ^ 2)) = N3.frac (30577193606909053151134372556241313981750465295635346993339801864983085090569474258081) (3016807786605571826200075063283841421381224681421262319741577147139401349316524093951899875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3016807786605571826200075063283841421381224681421262319741577147139401349316524093951899875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3016807786605571826200075063283841421381224681421262319741577147139401349316524093951899875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30577193606909053151134372556241313981750465295635346993339801864983085090569474258081 : Int) * 3016807786605571826200075063283841421381224681421262319741577147139401349316524093951899875390625 = (30577193606909053151134372556241313981750465295635346993339801864983085090569474258081 : Int) * 3016807786605571826200075063283841421381224681421262319741577147139401349316524093951899875390625 := rfl
  have hBridge19 : (q11EdgeS001G025082F03LogP3 * (q11EdgeS001G025082F03LogY ^ 2)) = q11EdgeS001G025082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F03LogY ^ 2) 3 q11EdgeS001G025082F03LogP3 q11EdgeS001G025082F03LogP4 q11EdgeS001G025082F03LogP3_exact hBridge19
theorem q11EdgeS001G025082F03LogP5_exact : (q11EdgeS001G025082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G025082F03LogP5 := by
  have hBridge1 : q11EdgeS001G025082F03LogP5 = N3.frac (71903002996198301081395495107655619253551627538787748054060519074228754908493855275260687466971213908778601) (3975891739985535651346649836550132415433481025047732060119897356694636044560067797115085526708486231687620917047353515625) := rfl
  have hBridge2 : q11EdgeS001G025082F03LogP4 = N3.frac (30577193606909053151134372556241313981750465295635346993339801864983085090569474258081) (3016807786605571826200075063283841421381224681421262319741577147139401349316524093951899875390625) := rfl
  have hBridge3 : q11EdgeS001G025082F03LogY = N3.frac (48492514339) (1148004142115) := rfl
  have hInt4 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48492514339 : Int) * (48492514339 : Int) * (1317913510313197116673225 : Int) = (2351523946918120606921 : Int) * 1148004142115 * 1148004142115 := rfl
  have hBridge8 : (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) = N3.frac (2351523946918120606921) (1317913510313197116673225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F03LogY ^ 2) = (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) := pow_two q11EdgeS001G025082F03LogY
  have hBridge10 : (q11EdgeS001G025082F03LogY ^ 2) = N3.frac (2351523946918120606921) (1317913510313197116673225) := hBridge9.trans hBridge8
  have hInt11 : (3016807786605571826200075063283841421381224681421262319741577147139401349316524093951899875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3975891739985535651346649836550132415433481025047732060119897356694636044560067797115085526708486231687620917047353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30577193606909053151134372556241313981750465295635346993339801864983085090569474258081 : Int) * (2351523946918120606921 : Int) * (3975891739985535651346649836550132415433481025047732060119897356694636044560067797115085526708486231687620917047353515625 : Int) = (71903002996198301081395495107655619253551627538787748054060519074228754908493855275260687466971213908778601 : Int) * 3016807786605571826200075063283841421381224681421262319741577147139401349316524093951899875390625 * 1317913510313197116673225 := rfl
  have hBridge15 : (q11EdgeS001G025082F03LogP4 * (q11EdgeS001G025082F03LogY ^ 2)) = N3.frac (71903002996198301081395495107655619253551627538787748054060519074228754908493855275260687466971213908778601) (3975891739985535651346649836550132415433481025047732060119897356694636044560067797115085526708486231687620917047353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3975891739985535651346649836550132415433481025047732060119897356694636044560067797115085526708486231687620917047353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3975891739985535651346649836550132415433481025047732060119897356694636044560067797115085526708486231687620917047353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71903002996198301081395495107655619253551627538787748054060519074228754908493855275260687466971213908778601 : Int) * 3975891739985535651346649836550132415433481025047732060119897356694636044560067797115085526708486231687620917047353515625 = (71903002996198301081395495107655619253551627538787748054060519074228754908493855275260687466971213908778601 : Int) * 3975891739985535651346649836550132415433481025047732060119897356694636044560067797115085526708486231687620917047353515625 := rfl
  have hBridge19 : (q11EdgeS001G025082F03LogP4 * (q11EdgeS001G025082F03LogY ^ 2)) = q11EdgeS001G025082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F03LogY ^ 2) 4 q11EdgeS001G025082F03LogP4 q11EdgeS001G025082F03LogP5 q11EdgeS001G025082F03LogP4_exact hBridge19
theorem q11EdgeS001G025082F03LogP6_exact : (q11EdgeS001G025082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G025082F03LogP6 := by
  have hBridge1 : q11EdgeS001G025082F03LogP6 = N3.frac (169081633400885680707731267486697959186061361087259346621257357848231549139983540980210464194326373492848448919443471879937297521) (5239881439669582468664760877197425786535938347382397519158023652859199670165676556120517314374449386161348020543887835436588542155415508056640625) := rfl
  have hBridge2 : q11EdgeS001G025082F03LogP5 = N3.frac (71903002996198301081395495107655619253551627538787748054060519074228754908493855275260687466971213908778601) (3975891739985535651346649836550132415433481025047732060119897356694636044560067797115085526708486231687620917047353515625) := rfl
  have hBridge3 : q11EdgeS001G025082F03LogY = N3.frac (48492514339) (1148004142115) := rfl
  have hInt4 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48492514339 : Int) * (48492514339 : Int) * (1317913510313197116673225 : Int) = (2351523946918120606921 : Int) * 1148004142115 * 1148004142115 := rfl
  have hBridge8 : (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) = N3.frac (2351523946918120606921) (1317913510313197116673225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F03LogY ^ 2) = (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) := pow_two q11EdgeS001G025082F03LogY
  have hBridge10 : (q11EdgeS001G025082F03LogY ^ 2) = N3.frac (2351523946918120606921) (1317913510313197116673225) := hBridge9.trans hBridge8
  have hInt11 : (3975891739985535651346649836550132415433481025047732060119897356694636044560067797115085526708486231687620917047353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5239881439669582468664760877197425786535938347382397519158023652859199670165676556120517314374449386161348020543887835436588542155415508056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71903002996198301081395495107655619253551627538787748054060519074228754908493855275260687466971213908778601 : Int) * (2351523946918120606921 : Int) * (5239881439669582468664760877197425786535938347382397519158023652859199670165676556120517314374449386161348020543887835436588542155415508056640625 : Int) = (169081633400885680707731267486697959186061361087259346621257357848231549139983540980210464194326373492848448919443471879937297521 : Int) * 3975891739985535651346649836550132415433481025047732060119897356694636044560067797115085526708486231687620917047353515625 * 1317913510313197116673225 := rfl
  have hBridge15 : (q11EdgeS001G025082F03LogP5 * (q11EdgeS001G025082F03LogY ^ 2)) = N3.frac (169081633400885680707731267486697959186061361087259346621257357848231549139983540980210464194326373492848448919443471879937297521) (5239881439669582468664760877197425786535938347382397519158023652859199670165676556120517314374449386161348020543887835436588542155415508056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5239881439669582468664760877197425786535938347382397519158023652859199670165676556120517314374449386161348020543887835436588542155415508056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5239881439669582468664760877197425786535938347382397519158023652859199670165676556120517314374449386161348020543887835436588542155415508056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169081633400885680707731267486697959186061361087259346621257357848231549139983540980210464194326373492848448919443471879937297521 : Int) * 5239881439669582468664760877197425786535938347382397519158023652859199670165676556120517314374449386161348020543887835436588542155415508056640625 = (169081633400885680707731267486697959186061361087259346621257357848231549139983540980210464194326373492848448919443471879937297521 : Int) * 5239881439669582468664760877197425786535938347382397519158023652859199670165676556120517314374449386161348020543887835436588542155415508056640625 := rfl
  have hBridge19 : (q11EdgeS001G025082F03LogP5 * (q11EdgeS001G025082F03LogY ^ 2)) = q11EdgeS001G025082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F03LogY ^ 2) 5 q11EdgeS001G025082F03LogP5 q11EdgeS001G025082F03LogP6 q11EdgeS001G025082F03LogP5_exact hBridge19
def q11EdgeS001G025082F03LogPositive : QI := ⟨((3903560541181 : Rat) / 1099511627776), ((3903560541183 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G025082F03LogPositive_exact : logPos q11EdgeS001G025082F03LogArgument q11EdgeS001G025082F03LogK = q11EdgeS001G025082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G025082F03LogArgument q11EdgeS001G025082F03LogK q11EdgeS001G025082F03LogDown q11EdgeS001G025082F03LogUp q11EdgeS001G025082F03LogY q11EdgeS001G025082F03LogH0 q11EdgeS001G025082F03LogP6 q11EdgeS001G025082F03LogPositive
    q11EdgeS001G025082F03LogDown_exact q11EdgeS001G025082F03LogUp_exact q11EdgeS001G025082F03LogY_exact q11EdgeS001G025082F03LogH0_exact q11EdgeS001G025082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F03LogDown = N3.frac (598248328227) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G025082F03LogUp = N3.frac (1196496656455) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G025082F03LogY = N3.frac (48492514339) (1148004142115) := rfl
  have hBridge7 : q11EdgeS001G025082F03LogH0 = N3.frac (2756933468544438084722520520425247504342427146977202674280923263328031668493015123498785247408235757627448323583674791796188) (2755292975809976206383228336729241763895402350358078317663088868189382778880126983400754270008980958559521295513815986328125) := rfl
  have hBridge8 : q11EdgeS001G025082F03LogP6 = N3.frac (169081633400885680707731267486697959186061361087259346621257357848231549139983540980210464194326373492848448919443471879937297521) (5239881439669582468664760877197425786535938347382397519158023652859199670165676556120517314374449386161348020543887835436588542155415508056640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (598248328227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598248328226 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G025082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1148004142115 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148004142114 rfl
  have hInt15 : (0 : Int) * 1148004142115 ≤ (48492514339 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48492514339 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G025082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2755292975809976206383228336729241763895402350358078317663088868189382778880126983400754270008980958559521295513815986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3163087748970217182067540233631011536195170755815580362128796787726758690419634918001245750985583258676493611021411719514591709521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48492514339 : Int) * (2756933468544438084722520520425247504342427146977202674280923263328031668493015123498785247408235757627448323583674791796188 : Int) * (3163087748970217182067540233631011536195170755815580362128796787726758690419634918001245750985583258676493611021411719514591709521484375 : Int) = (133690635755060169282104523172943056981949113190854861188676817861093248545043630397608699459025535063441566451362861707489486155539732 : Int) * 1148004142115 * 2755292975809976206383228336729241763895402350358078317663088868189382778880126983400754270008980958559521295513815986328125 := rfl
  have hBridge21 : (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogH0) = N3.frac (133690635755060169282104523172943056981949113190854861188676817861093248545043630397608699459025535063441566451362861707489486155539732) (3163087748970217182067540233631011536195170755815580362128796787726758690419634918001245750985583258676493611021411719514591709521484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3163087748970217182067540233631011536195170755815580362128796787726758690419634918001245750985583258676493611021411719514591709521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3163087748970217182067540233631011536195170755815580362128796787726758690419634918001245750985583258676493611021411719514591709521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (133690635755060169282104523172943056981949113190854861188676817861093248545043630397608699459025535063441566451362861707489486155539732 : Int) * (3163087748970217182067540233631011536195170755815580362128796787726758690419634918001245750985583258676493611021411719514591709521484375 : Int) = (267381271510120338564209046345886113963898226381709722377353635722186497090087260795217398918051070126883132902725723414978972311079464 : Int) * 1 * 3163087748970217182067540233631011536195170755815580362128796787726758690419634918001245750985583258676493611021411719514591709521484375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogH0)) = N3.frac (267381271510120338564209046345886113963898226381709722377353635722186497090087260795217398918051070126883132902725723414978972311079464) (3163087748970217182067540233631011536195170755815580362128796787726758690419634918001245750985583258676493611021411719514591709521484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5239881439669582468664760877197425786535938347382397519158023652859199670165676556120517314374449386161348020543887835436588542155415508056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6015405596932190150999732680358645655558569020103260119832911220719504084234038474727702132038443525435646687296439350227165125819366293327930591531982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48492514339 : Int) * (169081633400885680707731267486697959186061361087259346621257357848231549139983540980210464194326373492848448919443471879937297521 : Int) * (6015405596932190150999732680358645655558569020103260119832911220719504084234038474727702132038443525435646687296439350227165125819366293327930591531982421875 : Int) = (8199193532153990207019434156757345277592117321457780496243093627664622582462834979206850050181217749047822923180021616037802686458001653619 : Int) * 1148004142115 * 5239881439669582468664760877197425786535938347382397519158023652859199670165676556120517314374449386161348020543887835436588542155415508056640625 := rfl
  have hBridge31 : (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogP6) = N3.frac (8199193532153990207019434156757345277592117321457780496243093627664622582462834979206850050181217749047822923180021616037802686458001653619) (6015405596932190150999732680358645655558569020103260119832911220719504084234038474727702132038443525435646687296439350227165125819366293327930591531982421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1148004142115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (48492514339 : Int) * (48492514339 : Int) * (1317913510313197116673225 : Int) = (2351523946918120606921 : Int) * 1148004142115 * 1148004142115 := rfl
  have hBridge36 : (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) = N3.frac (2351523946918120606921) (1317913510313197116673225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G025082F03LogY ^ 2) = (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogY) := pow_two q11EdgeS001G025082F03LogY
  have hBridge38 : (q11EdgeS001G025082F03LogY ^ 2) = N3.frac (2351523946918120606921) (1317913510313197116673225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1317913510313197116673225 - (2351523946918120606921 : Int) * 1) * (1317913510313197116673225 : Int) = (1315561986366278996066304 : Int) * 1 * 1317913510313197116673225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G025082F03LogY ^ 2)) = N3.frac (1315561986366278996066304) (1317913510313197116673225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6015405596932190150999732680358645655558569020103260119832911220719504084234038474727702132038443525435646687296439350227165125819366293327930591531982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1317913510313197116673225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6004672441682685391132082784051784485930170635963234263101494412472847674658562949199537828719015098378383421598012079764667643389352143444613529600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1315561986366278996066304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (8199193532153990207019434156757345277592117321457780496243093627664622582462834979206850050181217749047822923180021616037802686458001653619 : Int) * 1317913510313197116673225 * (6004672441682685391132082784051784485930170635963234263101494412472847674658562949199537828719015098378383421598012079764667643389352143444613529600000000000 : Int) = (8199193532153990207019434156757345277592117321457780496243093627664622582462834979206850050181217749047822923180021616037802686458001653619 : Int) * 6015405596932190150999732680358645655558569020103260119832911220719504084234038474727702132038443525435646687296439350227165125819366293327930591531982421875 * (1315561986366278996066304 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogP6) / ((1 : Rat) - (q11EdgeS001G025082F03LogY ^ 2))) = N3.frac (8199193532153990207019434156757345277592117321457780496243093627664622582462834979206850050181217749047822923180021616037802686458001653619) (6004672441682685391132082784051784485930170635963234263101494412472847674658562949199537828719015098378383421598012079764667643389352143444613529600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6004672441682685391132082784051784485930170635963234263101494412472847674658562949199537828719015098378383421598012079764667643389352143444613529600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3002336220841342695566041392025892242965085317981617131550747206236423837329281474599768914359507549189191710799006039882333821694676071722306764800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (8199193532153990207019434156757345277592117321457780496243093627664622582462834979206850050181217749047822923180021616037802686458001653619 : Int) * (3002336220841342695566041392025892242965085317981617131550747206236423837329281474599768914359507549189191710799006039882333821694676071722306764800000000000 : Int) = (8199193532153990207019434156757345277592117321457780496243093627664622582462834979206850050181217749047822923180021616037802686458001653619 : Int) * 1 * 6004672441682685391132082784051784485930170635963234263101494412472847674658562949199537828719015098378383421598012079764667643389352143444613529600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogP6) / ((1 : Rat) - (q11EdgeS001G025082F03LogY ^ 2)))) = N3.frac (8199193532153990207019434156757345277592117321457780496243093627664622582462834979206850050181217749047822923180021616037802686458001653619) (3002336220841342695566041392025892242965085317981617131550747206236423837329281474599768914359507549189191710799006039882333821694676071722306764800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G025082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G025082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G025082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G025082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1196496656455 : Int) * 549755813888 - (598248328227 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G025082F03LogUp - q11EdgeS001G025082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1196496656454 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (598248328227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1196496656454 : Int) = (1 : Int) * 1099511627776 * (598248328227 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G025082F03LogUp - q11EdgeS001G025082F03LogDown) / q11EdgeS001G025082F03LogDown) = N3.frac (1) (1196496656454) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3163087748970217182067540233631011536195170755815580362128796787726758690419634918001245750985583258676493611021411719514591709521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3002336220841342695566041392025892242965085317981617131550747206236423837329281474599768914359507549189191710799006039882333821694676071722306764800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (63049060637668196606886869232543737102266791677613959762565691330964900583914910966595147201549658532973025926779126837529010255588197506168442060800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((267381271510120338564209046345886113963898226381709722377353635722186497090087260795217398918051070126883132902725723414978972311079464 : Int) * 3002336220841342695566041392025892242965085317981617131550747206236423837329281474599768914359507549189191710799006039882333821694676071722306764800000000000 - (8199193532153990207019434156757345277592117321457780496243093627664622582462834979206850050181217749047822923180021616037802686458001653619 : Int) * 3163087748970217182067540233631011536195170755815580362128796787726758690419634918001245750985583258676493611021411719514591709521484375) * (63049060637668196606886869232543737102266791677613959762565691330964900583914910966595147201549658532973025926779126837529010255588197506168442060800000000000 : Int) = (5329646010075685818668177806654774879470946862073862684986682435944623467319256217026169367703329880334163688195557606234116216880110080905783819688813104017 : Int) * 3163087748970217182067540233631011536195170755815580362128796787726758690419634918001245750985583258676493611021411719514591709521484375 * 3002336220841342695566041392025892242965085317981617131550747206236423837329281474599768914359507549189191710799006039882333821694676071722306764800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogP6) / ((1 : Rat) - (q11EdgeS001G025082F03LogY ^ 2))))) = N3.frac (5329646010075685818668177806654774879470946862073862684986682435944623467319256217026169367703329880334163688195557606234116216880110080905783819688813104017) (63049060637668196606886869232543737102266791677613959762565691330964900583914910966595147201549658532973025926779126837529010255588197506168442060800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G025082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (63049060637668196606886869232543737102266791677613959762565691330964900583914910966595147201549658532973025926779126837529010255588197506168442060800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (123142696557945696497825916469811986527864827495339765161261115880790821452958810481631146878026676822212941263240482104548848155445698254235238400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5329646010075685818668177806654774879470946862073862684986682435944623467319256217026169367703329880334163688195557606234116216880110080905783819688813104017 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 63049060637668196606886869232543737102266791677613959762565691330964900583914910966595147201549658532973025926779126837529010255588197506168442060800000000000) * (123142696557945696497825916469811986527864827495339765161261115880790821452958810481631146878026676822212941263240482104548848155445698254235238400000000000000000000 : Int) = (437189529491873781100519054915244805473856521768697651494713322358653575178617978032017706566111617860375076992082276084252697592630182559999457903315109576747003189 : Int) * 63049060637668196606886869232543737102266791677613959762565691330964900583914910966595147201549658532973025926779126837529010255588197506168442060800000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogP6) / ((1 : Rat) - (q11EdgeS001G025082F03LogY ^ 2))))) + ((q11EdgeS001G025082F03LogK : Rat) * L2.lo)) = N3.frac (437189529491873781100519054915244805473856521768697651494713322358653575178617978032017706566111617860375076992082276084252697592630182559999457903315109576747003189) (123142696557945696497825916469811986527864827495339765161261115880790821452958810481631146878026676822212941263240482104548848155445698254235238400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3163087748970217182067540233631011536195170755815580362128796787726758690419634918001245750985583258676493611021411719514591709521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3002336220841342695566041392025892242965085317981617131550747206236423837329281474599768914359507549189191710799006039882333821694676071722306764800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12609812127533639321377373846508747420453358335522791952513138266192980116782982193319029440309931706594605185355825367505802051117639501233688412160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((267381271510120338564209046345886113963898226381709722377353635722186497090087260795217398918051070126883132902725723414978972311079464 : Int) * 3002336220841342695566041392025892242965085317981617131550747206236423837329281474599768914359507549189191710799006039882333821694676071722306764800000000000 + (8199193532153990207019434156757345277592117321457780496243093627664622582462834979206850050181217749047822923180021616037802686458001653619 : Int) * 3163087748970217182067540233631011536195170755815580362128796787726758690419634918001245750985583258676493611021411719514591709521484375) * (12609812127533639321377373846508747420453358335522791952513138266192980116782982193319029440309931706594605185355825367505802051117639501233688412160000000000 : Int) = (1065929202015137232606861231424472714857436289176472868771121987434280861905837715788063566228479801404373159161340613248535798088203590898699330184976511203 : Int) * 3163087748970217182067540233631011536195170755815580362128796787726758690419634918001245750985583258676493611021411719514591709521484375 * 3002336220841342695566041392025892242965085317981617131550747206236423837329281474599768914359507549189191710799006039882333821694676071722306764800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogP6) / ((1 : Rat) - (q11EdgeS001G025082F03LogY ^ 2))))) = N3.frac (1065929202015137232606861231424472714857436289176472868771121987434280861905837715788063566228479801404373159161340613248535798088203590898699330184976511203) (12609812127533639321377373846508747420453358335522791952513138266192980116782982193319029440309931706594605185355825367505802051117639501233688412160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (12609812127533639321377373846508747420453358335522791952513138266192980116782982193319029440309931706594605185355825367505802051117639501233688412160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1196496656454 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (12609812127533639321377373846508747420453358335522791952513138266192980116782982193319029440309931706594605185355825367505802051117639501233688412160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1065929202015137232606861231424472714857436289176472868771121987434280861905837715788063566228479801404373159161340613248535798088203590898699330184976511203 : Int) * 1196496656454 + (1 : Int) * 12609812127533639321377373846508747420453358335522791952513138266192980116782982193319029440309931706594605185355825367505802051117639501233688412160000000000) * (12609812127533639321377373846508747420453358335522791952513138266192980116782982193319029440309931706594605185355825367505802051117639501233688412160000000000 : Int) = (1065929202025676177333129616762652487340624182610155858284325202532542597968376407868110980910913734737894256752419904053512211947939869308153881224976511203 : Int) * 12609812127533639321377373846508747420453358335522791952513138266192980116782982193319029440309931706594605185355825367505802051117639501233688412160000000000 * 1196496656454 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogP6) / ((1 : Rat) - (q11EdgeS001G025082F03LogY ^ 2))))) + ((q11EdgeS001G025082F03LogUp - q11EdgeS001G025082F03LogDown) / q11EdgeS001G025082F03LogDown)) = N3.frac (1065929202025676177333129616762652487340624182610155858284325202532542597968376407868110980910913734737894256752419904053512211947939869308153881224976511203) (12609812127533639321377373846508747420453358335522791952513138266192980116782982193319029440309931706594605185355825367505802051117639501233688412160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G025082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (12609812127533639321377373846508747420453358335522791952513138266192980116782982193319029440309931706594605185355825367505802051117639501233688412160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (123142696557945696497825916469811986527864827495339765161261115880790821452958810481631146878026676822212941263240482104548848155445698254235238400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1065929202025676177333129616762652487340624182610155858284325202532542597968376407868110980910913734737894256752419904053512211947939869308153881224976511203 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 12609812127533639321377373846508747420453358335522791952513138266192980116782982193319029440309931706594605185355825367505802051117639501233688412160000000000) * (123142696557945696497825916469811986527864827495339765161261115880790821452958810481631146878026676822212941263240482104548848155445698254235238400000000000000000000 : Int) = (437189529491976701155817327533109704966564741294361001674295895669407792603101287170629444925038987681055317874063311644210334257656520254965533367600286216451773131 : Int) * 12609812127533639321377373846508747420453358335522791952513138266192980116782982193319029440309931706594605185355825367505802051117639501233688412160000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogP6) / ((1 : Rat) - (q11EdgeS001G025082F03LogY ^ 2))))) + ((q11EdgeS001G025082F03LogUp - q11EdgeS001G025082F03LogDown) / q11EdgeS001G025082F03LogDown)) + ((q11EdgeS001G025082F03LogK : Rat) * L2.hi)) = N3.frac (437189529491976701155817327533109704966564741294361001674295895669407792603101287170629444925038987681055317874063311644210334257656520254965533367600286216451773131) (123142696557945696497825916469811986527864827495339765161261115880790821452958810481631146878026676822212941263240482104548848155445698254235238400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (123142696557945696497825916469811986527864827495339765161261115880790821452958810481631146878026676822212941263240482104548848155445698254235238400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3903560541181 : Int) * 123142696557945696497825916469811986527864827495339765161261115880790821452958810481631146878026676822212941263240482104548848155445698254235238400000000000000000000 ≤ (437189529491873781100519054915244805473856521768697651494713322358653575178617978032017706566111617860375076992082276084252697592630182559999457903315109576747003189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11530275504299863539370604055752108050630910178713280964435651154803998663502625344195139093336873908927135335671323070085078172116610967031606984903875267252977664 rfl
  have hInt114 : (437189529491873781100519054915244805473856521768697651494713322358653575178617978032017706566111617860375076992082276084252697592630182559999457903315109576747003189 : Int) * 1099511627776 < ((3903560541181 : Int)+1) * 123142696557945696497825916469811986527864827495339765161261115880790821452958810481631146878026676822212941263240482104548848155445698254235238400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111612421053645832958455312414059878477233917316626484196825464725986822789456185137436007784689802913285805927569159034463769983329087287203631415096124732747022335 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogP6) / ((1 : Rat) - (q11EdgeS001G025082F03LogY ^ 2))))) + ((q11EdgeS001G025082F03LogK : Rat) * L2.lo))) = N3.frac (3903560541181) 1099511627776 := root129_rdn_cert (3903560541181 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (123142696557945696497825916469811986527864827495339765161261115880790821452958810481631146878026676822212941263240482104548848155445698254235238400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3903560541183 : Int)-1) * 123142696557945696497825916469811986527864827495339765161261115880790821452958810481631146878026676822212941263240482104548848155445698254235238400000000000000000000 < (437189529491976701155817327533109704966564741294361001674295895669407792603101287170629444925038987681055317874063311644210334257656520254965533367600286216451773131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1549376478153826311189146468191214799622844821710616913397621924678763948552670747815325109779076833464510163591576130624838920688307547445887974385346267270086655 rfl
  have hInt118 : (437189529491976701155817327533109704966564741294361001674295895669407792603101287170629444925038987681055317874063311644210334257656520254965533367600286216451773131 : Int) * 1099511627776 ≤ (3903560541183 : Int) * 123142696557945696497825916469811986527864827495339765161261115880790821452958810481631146878026676822212941263240482104548848155445698254235238400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121593320079791870186636770001620771728241982673629148247863493956112057504406139733815821768247599988748431099648905973924009234757390706789350425614653732729913344 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogP6) / ((1 : Rat) - (q11EdgeS001G025082F03LogY ^ 2))))) + ((q11EdgeS001G025082F03LogUp - q11EdgeS001G025082F03LogDown) / q11EdgeS001G025082F03LogDown)) + ((q11EdgeS001G025082F03LogK : Rat) * L2.hi))) = N3.frac (3903560541183) 1099511627776 := root129_rup_cert (3903560541183 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G025082F03LogPositive.lo = N3.frac (3903560541181) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G025082F03LogPositive.hi = N3.frac (3903560541183) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3903560541181 : Int) * 1099511627776 = (3903560541181 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogP6) / ((1 : Rat) - (q11EdgeS001G025082F03LogY ^ 2))))) + ((q11EdgeS001G025082F03LogK : Rat) * L2.lo))) = q11EdgeS001G025082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3903560541183 : Int) * 1099511627776 = (3903560541183 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082F03LogY * q11EdgeS001G025082F03LogP6) / ((1 : Rat) - (q11EdgeS001G025082F03LogY ^ 2))))) + ((q11EdgeS001G025082F03LogUp - q11EdgeS001G025082F03LogDown) / q11EdgeS001G025082F03LogDown)) + ((q11EdgeS001G025082F03LogK : Rat) * L2.hi))) = q11EdgeS001G025082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G025082F03LogValue : QI := ⟨((3903560541181 : Rat) / 1099511627776), ((3903560541183 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G025082F03LogValue_exact : logI q11EdgeS001G025082F03LogArgument = q11EdgeS001G025082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G025082F03LogArgument q11EdgeS001G025082F03LogK q11EdgeS001G025082F03LogPositive q11EdgeS001G025082F03LogValue q11EdgeS001G025082F03LogK_exact q11EdgeS001G025082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F03LogArgument = N3.frac (54685825540619833604382963725317136030871241) (1570410287297381224857460033634556025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570410287297381224857460033634556025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570410287297381224857460033634556024999999 rfl
  have hInt7 : (0 : Int) * 1570410287297381224857460033634556025000000 < (54685825540619833604382963725317136030871241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54685825540619833604382963725317136030871240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G025082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082F03LogPositive.lo = N3.frac (3903560541181) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G025082F03LogPositive.hi = N3.frac (3903560541183) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G025082F03LogValue.lo = N3.frac (3903560541181) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G025082F03LogValue.hi = N3.frac (3903560541183) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3903560541181 : Int) * 1099511627776 = (3903560541181 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G025082F03LogPositive.lo = q11EdgeS001G025082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3903560541183 : Int) * 1099511627776 = (3903560541183 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G025082F03LogPositive.hi = q11EdgeS001G025082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G025082F03AtanMagnitude : Rat := ((7393585771230967748829 : Rat) / 143927009525000000000)
def q11EdgeS001G025082F03AtanReduced : Rat := ((143927009525000000000 : Rat) / 7393585771230967748829)
def q11EdgeS001G025082F03AtanRatio : Rat := ((143927009525000000000 : Rat) / 7393585771230967748829)
def q11EdgeS001G025082F03AtanDown : Rat := ((5350902303 : Rat) / 274877906944)
def q11EdgeS001G025082F03AtanUp : Rat := ((21403609213 : Rat) / 1099511627776)
def q11EdgeS001G025082F03AtanIndex : Nat := 0
theorem q11EdgeS001G025082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G025082F03AtanArgument = q11EdgeS001G025082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G025082F03AtanArgument = N3.frac (7393585771230967748829) (143927009525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (0 : Int) * 143927009525000000000 ≤ (7393585771230967748829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7393585771230967748829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G025082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G025082F03AtanMagnitude = N3.frac (7393585771230967748829) (143927009525000000000) := rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7393585771230967748829 : Int) * 143927009525000000000 = (7393585771230967748829 : Int) * 143927009525000000000 := rfl
  have hBridge11 : q11EdgeS001G025082F03AtanArgument = q11EdgeS001G025082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G025082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G025082F03AtanMagnitude = q11EdgeS001G025082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G025082F03AtanMagnitude = N3.frac (7393585771230967748829) (143927009525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (1 : Int) * 143927009525000000000 < (7393585771230967748829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7249658761705967748828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G025082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7393585771230967748829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7393585771230967748829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 143927009525000000000 * (7393585771230967748829 : Int) = (143927009525000000000 : Int) * 1 * (7393585771230967748829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G025082F03AtanMagnitude) = N3.frac (143927009525000000000) (7393585771230967748829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G025082F03AtanReduced = N3.frac (143927009525000000000) (7393585771230967748829) := rfl
  have hInt14 : (7393585771230967748829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7393585771230967748829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (143927009525000000000 : Int) * 7393585771230967748829 = (143927009525000000000 : Int) * 7393585771230967748829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G025082F03AtanMagnitude) = q11EdgeS001G025082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G025082F03AtanIndex_exact : atIdx q11EdgeS001G025082F03AtanReduced = q11EdgeS001G025082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G025082F03AtanReduced = N3.frac (143927009525000000000) (7393585771230967748829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7393585771230967748829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7393585771230967748828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (143927009525000000000 : Int) * 8 < (1 : Int) * 7393585771230967748829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6242169695030967748828 rfl
  have hBridge13 : q11EdgeS001G025082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G025082F03AtanIndex]
theorem q11EdgeS001G025082F03AtanRatio_exact : (q11EdgeS001G025082F03AtanReduced - (q11EdgeS001G025082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G025082F03AtanReduced * ((q11EdgeS001G025082F03AtanIndex : Rat) / 4)) = q11EdgeS001G025082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G025082F03AtanReduced = N3.frac (143927009525000000000) (7393585771230967748829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G025082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G025082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G025082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G025082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7393585771230967748829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7393585771230967748829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((143927009525000000000 : Int) * 1 - (0 : Int) * 7393585771230967748829) * (7393585771230967748829 : Int) = (143927009525000000000 : Int) * 7393585771230967748829 * 1 := rfl
  have hBridge16 : (q11EdgeS001G025082F03AtanReduced - ((q11EdgeS001G025082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (143927009525000000000) (7393585771230967748829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7393585771230967748829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143927009525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7393585771230967748829 * 1 := rfl
  have hBridge22 : (q11EdgeS001G025082F03AtanReduced * ((q11EdgeS001G025082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G025082F03AtanReduced * ((q11EdgeS001G025082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7393585771230967748829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7393585771230967748829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (143927009525000000000 : Int) * 1 * (7393585771230967748829 : Int) = (143927009525000000000 : Int) * 7393585771230967748829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082F03AtanReduced - ((q11EdgeS001G025082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082F03AtanReduced * ((q11EdgeS001G025082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (143927009525000000000) (7393585771230967748829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G025082F03AtanRatio = N3.frac (143927009525000000000) (7393585771230967748829) := rfl
  have hInt35 : (7393585771230967748829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7393585771230967748829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (143927009525000000000 : Int) * 7393585771230967748829 = (143927009525000000000 : Int) * 7393585771230967748829 := rfl
  have hBridge38 : ((q11EdgeS001G025082F03AtanReduced - ((q11EdgeS001G025082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082F03AtanReduced * ((q11EdgeS001G025082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G025082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G025082F03AtanDown_exact : rdn q11EdgeS001G025082F03AtanRatio = q11EdgeS001G025082F03AtanDown := by
  have hBridge1 : q11EdgeS001G025082F03AtanRatio = N3.frac (143927009525000000000) (7393585771230967748829) := rfl
  have hInt2 : 0 < (7393585771230967748829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21403609212 : Int) * 7393585771230967748829 ≤ (143927009525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 933340677888713387252 rfl
  have hInt4 : (143927009525000000000 : Int) * 1099511627776 < ((21403609212 : Int)+1) * 7393585771230967748829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6460245093342254361576 rfl
  have hBridge5 : (rdn q11EdgeS001G025082F03AtanRatio) = N3.frac (21403609212) 1099511627776 := root129_rdn_cert (21403609212 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082F03AtanDown = N3.frac (5350902303) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21403609212 : Int) * 274877906944 = (5350902303 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G025082F03AtanRatio) = q11EdgeS001G025082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G025082F03AtanUp_exact : rup q11EdgeS001G025082F03AtanRatio = q11EdgeS001G025082F03AtanUp := by
  have hBridge1 : q11EdgeS001G025082F03AtanRatio = N3.frac (143927009525000000000) (7393585771230967748829) := rfl
  have hInt2 : 0 < (7393585771230967748829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21403609213 : Int)-1) * 7393585771230967748829 < (143927009525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 933340677888713387251 rfl
  have hInt4 : (143927009525000000000 : Int) * 1099511627776 ≤ (21403609213 : Int) * 7393585771230967748829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6460245093342254361577 rfl
  have hBridge5 : (rup q11EdgeS001G025082F03AtanRatio) = N3.frac (21403609213) 1099511627776 := root129_rup_cert (21403609213 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082F03AtanUp = N3.frac (21403609213) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21403609213 : Int) * 1099511627776 = (21403609213 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G025082F03AtanRatio) = q11EdgeS001G025082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G025082F03AtanH0 : Rat := ((947991041208963329157620528087522193116823744412745391181073179038786703815752381905121027770023991548192197614713757 : Rat) / (385 * 2 ^ 380))
def q11EdgeS001G025082F03AtanH1 : Rat := ((12545289364795753632794940655122954805469922786493257143217406863093970422806609680428070909801 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS001G025082F03AtanH2 : Rat := ((33205666603745943950854142235025167832259955587454104493697770354252317 : Rat) / (385 * 2 ^ 228))
def q11EdgeS001G025082F03AtanH3 : Rat := ((62780395261385519591861618601024254616881826951 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G025082F03AtanH4 : Rat := ((830878811585951301276215 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G025082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082F03AtanP1 : Rat := ((28632155456250703809 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G025082F03AtanP2 : Rat := ((819800326070906948801461516207847108481 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G025082F03AtanP3 : Rat := ((23472650379147224501359497388213636403988310528121822904129 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G025082F03AtanP4 : Rat := ((672072574625965355491234715915627771331604835800206425337997854895912582127361 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G025082F03AtanP5 : Rat := ((19242886434573292266878501896403943337990410589491878861585543238992809925113201925901970725818049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G025082F03AtanP6 : Rat := ((550965315821680342136289859823205197990399178633054445954697130066217974111450610712182703317393291560194423525248641 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G025082F03AtanH6_exact : hsum (-q11EdgeS001G025082F03AtanDown ^ 2) 6 0 = q11EdgeS001G025082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G025082F03AtanDown = N3.frac (5350902303) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5350902303 : Int) * (5350902303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (28632155456250703809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F03AtanDown ^ 2) = (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) := pow_two q11EdgeS001G025082F03AtanDown
  have hBridge8 : (q11EdgeS001G025082F03AtanDown ^ 2) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F03AtanDown ^ 2)) = N3.frac (-28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G025082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G025082F03AtanH5_exact : hsum (-q11EdgeS001G025082F03AtanDown ^ 2) 5 1 = q11EdgeS001G025082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G025082F03AtanDown = N3.frac (5350902303) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5350902303 : Int) * (5350902303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (28632155456250703809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F03AtanDown ^ 2) = (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) := pow_two q11EdgeS001G025082F03AtanDown
  have hBridge8 : (q11EdgeS001G025082F03AtanDown ^ 2) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F03AtanDown ^ 2)) = N3.frac (-28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-28632155456250703809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F03AtanDown ^ 2)) * q11EdgeS001G025082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082F03AtanDown ^ 2)) * q11EdgeS001G025082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082F03AtanDown ^ 2)) * q11EdgeS001G025082F03AtanH6)) = q11EdgeS001G025082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F03AtanDown ^ 2) 5 0 q11EdgeS001G025082F03AtanH6 q11EdgeS001G025082F03AtanH5 q11EdgeS001G025082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fe795d1ed4615679 : q11EdgeS001G025082F03AtanH4 = N3.frac (830878811585951301276215) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G025082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F03AtanH4_exact : hsum (-q11EdgeS001G025082F03AtanDown ^ 2) 4 2 = q11EdgeS001G025082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G025082F03AtanDown = N3.frac (5350902303) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5350902303 : Int) * (5350902303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (28632155456250703809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F03AtanDown ^ 2) = (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) := pow_two q11EdgeS001G025082F03AtanDown
  have hBridge8 : (q11EdgeS001G025082F03AtanDown ^ 2) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F03AtanDown ^ 2)) = N3.frac (-28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F03AtanH4 = N3.frac (830878811585951301276215) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fe795d1ed4615679
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-28632155456250703809 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-28632155456250703809 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F03AtanDown ^ 2)) * q11EdgeS001G025082F03AtanH5) = N3.frac (-28632155456250703809) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-28632155456250703809 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830878811585951301276215 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082F03AtanDown ^ 2)) * q11EdgeS001G025082F03AtanH5)) = N3.frac (830878811585951301276215) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830878811585951301276215 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830878811585951301276215 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082F03AtanDown ^ 2)) * q11EdgeS001G025082F03AtanH5)) = q11EdgeS001G025082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F03AtanDown ^ 2) 4 1 q11EdgeS001G025082F03AtanH5 q11EdgeS001G025082F03AtanH4 q11EdgeS001G025082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8faf79c0f07a7324 : q11EdgeS001G025082F03AtanH3 = N3.frac (62780395261385519591861618601024254616881826951) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G025082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F03AtanH3_exact : hsum (-q11EdgeS001G025082F03AtanDown ^ 2) 3 3 = q11EdgeS001G025082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G025082F03AtanDown = N3.frac (5350902303) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5350902303 : Int) * (5350902303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (28632155456250703809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F03AtanDown ^ 2) = (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) := pow_two q11EdgeS001G025082F03AtanDown
  have hBridge8 : (q11EdgeS001G025082F03AtanDown ^ 2) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F03AtanDown ^ 2)) = N3.frac (-28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F03AtanH3 = N3.frac (62780395261385519591861618601024254616881826951) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8faf79c0f07a7324
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F03AtanH4 = N3.frac (830878811585951301276215) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fe795d1ed4615679
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-28632155456250703809 : Int) * (830878811585951301276215 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-2643316810959310671852007821933054851289215 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F03AtanDown ^ 2)) * q11EdgeS001G025082F03AtanH4) = N3.frac (-2643316810959310671852007821933054851289215) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-2643316810959310671852007821933054851289215 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62780395261385519591861618601024254616881826951 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082F03AtanDown ^ 2)) * q11EdgeS001G025082F03AtanH4)) = N3.frac (62780395261385519591861618601024254616881826951) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62780395261385519591861618601024254616881826951 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62780395261385519591861618601024254616881826951 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082F03AtanDown ^ 2)) * q11EdgeS001G025082F03AtanH4)) = q11EdgeS001G025082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F03AtanDown ^ 2) 3 2 q11EdgeS001G025082F03AtanH4 q11EdgeS001G025082F03AtanH3 q11EdgeS001G025082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_df0077bb1edd2803 : q11EdgeS001G025082F03AtanH2 = N3.frac (33205666603745943950854142235025167832259955587454104493697770354252317) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G025082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F03AtanH2_exact : hsum (-q11EdgeS001G025082F03AtanDown ^ 2) 2 4 = q11EdgeS001G025082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G025082F03AtanDown = N3.frac (5350902303) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5350902303 : Int) * (5350902303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (28632155456250703809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F03AtanDown ^ 2) = (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) := pow_two q11EdgeS001G025082F03AtanDown
  have hBridge8 : (q11EdgeS001G025082F03AtanDown ^ 2) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F03AtanDown ^ 2)) = N3.frac (-28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F03AtanH2 = N3.frac (33205666603745943950854142235025167832259955587454104493697770354252317) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_df0077bb1edd2803
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F03AtanH3 = N3.frac (62780395261385519591861618601024254616881826951) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8faf79c0f07a7324
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-28632155456250703809 : Int) * (62780395261385519591861618601024254616881826951 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-1797538036728855235124070436603431532201268223176160604375494556359 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F03AtanDown ^ 2)) * q11EdgeS001G025082F03AtanH3) = N3.frac (-1797538036728855235124070436603431532201268223176160604375494556359) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-1797538036728855235124070436603431532201268223176160604375494556359 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33205666603745943950854142235025167832259955587454104493697770354252317 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082F03AtanDown ^ 2)) * q11EdgeS001G025082F03AtanH3)) = N3.frac (33205666603745943950854142235025167832259955587454104493697770354252317) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33205666603745943950854142235025167832259955587454104493697770354252317 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33205666603745943950854142235025167832259955587454104493697770354252317 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082F03AtanDown ^ 2)) * q11EdgeS001G025082F03AtanH3)) = q11EdgeS001G025082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F03AtanDown ^ 2) 2 3 q11EdgeS001G025082F03AtanH3 q11EdgeS001G025082F03AtanH2 q11EdgeS001G025082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c57e2b3810ad242f : q11EdgeS001G025082F03AtanH1 = N3.frac (12545289364795753632794940655122954805469922786493257143217406863093970422806609680428070909801) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G025082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F03AtanH1_exact : hsum (-q11EdgeS001G025082F03AtanDown ^ 2) 1 5 = q11EdgeS001G025082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G025082F03AtanDown = N3.frac (5350902303) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5350902303 : Int) * (5350902303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (28632155456250703809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F03AtanDown ^ 2) = (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) := pow_two q11EdgeS001G025082F03AtanDown
  have hBridge8 : (q11EdgeS001G025082F03AtanDown ^ 2) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F03AtanDown ^ 2)) = N3.frac (-28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F03AtanH1 = N3.frac (12545289364795753632794940655122954805469922786493257143217406863093970422806609680428070909801) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c57e2b3810ad242f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F03AtanH2 = N3.frac (33205666603745943950854142235025167832259955587454104493697770354252317) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_df0077bb1edd2803
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-28632155456250703809 : Int) * (33205666603745943950854142235025167832259955587454104493697770354252317 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-950749808226886206228261826271555535707506162970053567072768309672794578514809887218975453 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F03AtanDown ^ 2)) * q11EdgeS001G025082F03AtanH2) = N3.frac (-950749808226886206228261826271555535707506162970053567072768309672794578514809887218975453) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-950749808226886206228261826271555535707506162970053567072768309672794578514809887218975453 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12545289364795753632794940655122954805469922786493257143217406863093970422806609680428070909801 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082F03AtanDown ^ 2)) * q11EdgeS001G025082F03AtanH2)) = N3.frac (12545289364795753632794940655122954805469922786493257143217406863093970422806609680428070909801) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12545289364795753632794940655122954805469922786493257143217406863093970422806609680428070909801 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12545289364795753632794940655122954805469922786493257143217406863093970422806609680428070909801 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082F03AtanDown ^ 2)) * q11EdgeS001G025082F03AtanH2)) = q11EdgeS001G025082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F03AtanDown ^ 2) 1 4 q11EdgeS001G025082F03AtanH2 q11EdgeS001G025082F03AtanH1 q11EdgeS001G025082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2f2755c0c0258d1d : q11EdgeS001G025082F03AtanH0 = N3.frac (947991041208963329157620528087522193116823744412745391181073179038786703815752381905121027770023991548192197614713757) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G025082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F03AtanH0_exact : hsum (-q11EdgeS001G025082F03AtanDown ^ 2) 0 6 = q11EdgeS001G025082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G025082F03AtanDown = N3.frac (5350902303) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5350902303 : Int) * (5350902303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (28632155456250703809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F03AtanDown ^ 2) = (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) := pow_two q11EdgeS001G025082F03AtanDown
  have hBridge8 : (q11EdgeS001G025082F03AtanDown ^ 2) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F03AtanDown ^ 2)) = N3.frac (-28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F03AtanH0 = N3.frac (947991041208963329157620528087522193116823744412745391181073179038786703815752381905121027770023991548192197614713757) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2f2755c0c0258d1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F03AtanH1 = N3.frac (12545289364795753632794940655122954805469922786493257143217406863093970422806609680428070909801) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c57e2b3810ad242f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-28632155456250703809 : Int) * (12545289364795753632794940655122954805469922786493257143217406863093970422806609680428070909801 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-119732891778826887843874322183514067907481782829419266432631000875976310899248432034753988144291058717288402044003 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F03AtanDown ^ 2)) * q11EdgeS001G025082F03AtanH1) = N3.frac (-119732891778826887843874322183514067907481782829419266432631000875976310899248432034753988144291058717288402044003) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-119732891778826887843874322183514067907481782829419266432631000875976310899248432034753988144291058717288402044003 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947991041208963329157620528087522193116823744412745391181073179038786703815752381905121027770023991548192197614713757 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082F03AtanDown ^ 2)) * q11EdgeS001G025082F03AtanH1)) = N3.frac (947991041208963329157620528087522193116823744412745391181073179038786703815752381905121027770023991548192197614713757) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947991041208963329157620528087522193116823744412745391181073179038786703815752381905121027770023991548192197614713757 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947991041208963329157620528087522193116823744412745391181073179038786703815752381905121027770023991548192197614713757 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082F03AtanDown ^ 2)) * q11EdgeS001G025082F03AtanH1)) = q11EdgeS001G025082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F03AtanDown ^ 2) 0 5 q11EdgeS001G025082F03AtanH1 q11EdgeS001G025082F03AtanH0 q11EdgeS001G025082F03AtanH1_exact hBridge33
theorem q11EdgeS001G025082F03AtanP0_exact : (q11EdgeS001G025082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G025082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G025082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6db751f97db24347 : q11EdgeS001G025082F03AtanP1 = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G025082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F03AtanP1_exact : (q11EdgeS001G025082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G025082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G025082F03AtanP1 = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6db751f97db24347
  have hBridge2 : q11EdgeS001G025082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082F03AtanDown = N3.frac (5350902303) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5350902303 : Int) * (5350902303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (28632155456250703809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F03AtanDown ^ 2) = (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) := pow_two q11EdgeS001G025082F03AtanDown
  have hBridge10 : (q11EdgeS001G025082F03AtanDown ^ 2) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (28632155456250703809 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (28632155456250703809 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F03AtanP0 * (q11EdgeS001G025082F03AtanDown ^ 2)) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28632155456250703809 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (28632155456250703809 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F03AtanP0 * (q11EdgeS001G025082F03AtanDown ^ 2)) = q11EdgeS001G025082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F03AtanDown ^ 2) 0 q11EdgeS001G025082F03AtanP0 q11EdgeS001G025082F03AtanP1 q11EdgeS001G025082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4adc8b24c4c4263c : q11EdgeS001G025082F03AtanP2 = N3.frac (819800326070906948801461516207847108481) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G025082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F03AtanP2_exact : (q11EdgeS001G025082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G025082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G025082F03AtanP2 = N3.frac (819800326070906948801461516207847108481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4adc8b24c4c4263c
  have hBridge2 : q11EdgeS001G025082F03AtanP1 = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6db751f97db24347
  have hBridge3 : q11EdgeS001G025082F03AtanDown = N3.frac (5350902303) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5350902303 : Int) * (5350902303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (28632155456250703809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F03AtanDown ^ 2) = (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) := pow_two q11EdgeS001G025082F03AtanDown
  have hBridge10 : (q11EdgeS001G025082F03AtanDown ^ 2) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28632155456250703809 : Int) * (28632155456250703809 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (819800326070906948801461516207847108481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F03AtanP1 * (q11EdgeS001G025082F03AtanDown ^ 2)) = N3.frac (819800326070906948801461516207847108481) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (819800326070906948801461516207847108481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (819800326070906948801461516207847108481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F03AtanP1 * (q11EdgeS001G025082F03AtanDown ^ 2)) = q11EdgeS001G025082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F03AtanDown ^ 2) 1 q11EdgeS001G025082F03AtanP1 q11EdgeS001G025082F03AtanP2 q11EdgeS001G025082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_552b8c48ae7e5bb3 : q11EdgeS001G025082F03AtanP3 = N3.frac (23472650379147224501359497388213636403988310528121822904129) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G025082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F03AtanP3_exact : (q11EdgeS001G025082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G025082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G025082F03AtanP3 = N3.frac (23472650379147224501359497388213636403988310528121822904129) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_552b8c48ae7e5bb3
  have hBridge2 : q11EdgeS001G025082F03AtanP2 = N3.frac (819800326070906948801461516207847108481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4adc8b24c4c4263c
  have hBridge3 : q11EdgeS001G025082F03AtanDown = N3.frac (5350902303) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5350902303 : Int) * (5350902303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (28632155456250703809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F03AtanDown ^ 2) = (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) := pow_two q11EdgeS001G025082F03AtanDown
  have hBridge10 : (q11EdgeS001G025082F03AtanDown ^ 2) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (819800326070906948801461516207847108481 : Int) * (28632155456250703809 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (23472650379147224501359497388213636403988310528121822904129 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F03AtanP2 * (q11EdgeS001G025082F03AtanDown ^ 2)) = N3.frac (23472650379147224501359497388213636403988310528121822904129) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23472650379147224501359497388213636403988310528121822904129 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (23472650379147224501359497388213636403988310528121822904129 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F03AtanP2 * (q11EdgeS001G025082F03AtanDown ^ 2)) = q11EdgeS001G025082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F03AtanDown ^ 2) 2 q11EdgeS001G025082F03AtanP2 q11EdgeS001G025082F03AtanP3 q11EdgeS001G025082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c31ecf246c3bb3a6 : q11EdgeS001G025082F03AtanP4 = N3.frac (672072574625965355491234715915627771331604835800206425337997854895912582127361) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G025082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F03AtanP4_exact : (q11EdgeS001G025082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G025082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G025082F03AtanP4 = N3.frac (672072574625965355491234715915627771331604835800206425337997854895912582127361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c31ecf246c3bb3a6
  have hBridge2 : q11EdgeS001G025082F03AtanP3 = N3.frac (23472650379147224501359497388213636403988310528121822904129) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_552b8c48ae7e5bb3
  have hBridge3 : q11EdgeS001G025082F03AtanDown = N3.frac (5350902303) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5350902303 : Int) * (5350902303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (28632155456250703809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F03AtanDown ^ 2) = (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) := pow_two q11EdgeS001G025082F03AtanDown
  have hBridge10 : (q11EdgeS001G025082F03AtanDown ^ 2) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23472650379147224501359497388213636403988310528121822904129 : Int) * (28632155456250703809 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (672072574625965355491234715915627771331604835800206425337997854895912582127361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F03AtanP3 * (q11EdgeS001G025082F03AtanDown ^ 2)) = N3.frac (672072574625965355491234715915627771331604835800206425337997854895912582127361) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (672072574625965355491234715915627771331604835800206425337997854895912582127361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (672072574625965355491234715915627771331604835800206425337997854895912582127361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F03AtanP3 * (q11EdgeS001G025082F03AtanDown ^ 2)) = q11EdgeS001G025082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F03AtanDown ^ 2) 3 q11EdgeS001G025082F03AtanP3 q11EdgeS001G025082F03AtanP4 q11EdgeS001G025082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_185f046d914270d0 : q11EdgeS001G025082F03AtanP5 = N3.frac (19242886434573292266878501896403943337990410589491878861585543238992809925113201925901970725818049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G025082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F03AtanP5_exact : (q11EdgeS001G025082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G025082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G025082F03AtanP5 = N3.frac (19242886434573292266878501896403943337990410589491878861585543238992809925113201925901970725818049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_185f046d914270d0
  have hBridge2 : q11EdgeS001G025082F03AtanP4 = N3.frac (672072574625965355491234715915627771331604835800206425337997854895912582127361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c31ecf246c3bb3a6
  have hBridge3 : q11EdgeS001G025082F03AtanDown = N3.frac (5350902303) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5350902303 : Int) * (5350902303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (28632155456250703809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F03AtanDown ^ 2) = (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) := pow_two q11EdgeS001G025082F03AtanDown
  have hBridge10 : (q11EdgeS001G025082F03AtanDown ^ 2) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (672072574625965355491234715915627771331604835800206425337997854895912582127361 : Int) * (28632155456250703809 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (19242886434573292266878501896403943337990410589491878861585543238992809925113201925901970725818049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F03AtanP4 * (q11EdgeS001G025082F03AtanDown ^ 2)) = N3.frac (19242886434573292266878501896403943337990410589491878861585543238992809925113201925901970725818049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19242886434573292266878501896403943337990410589491878861585543238992809925113201925901970725818049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (19242886434573292266878501896403943337990410589491878861585543238992809925113201925901970725818049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F03AtanP4 * (q11EdgeS001G025082F03AtanDown ^ 2)) = q11EdgeS001G025082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F03AtanDown ^ 2) 4 q11EdgeS001G025082F03AtanP4 q11EdgeS001G025082F03AtanP5 q11EdgeS001G025082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ce70fa63fab4118b : q11EdgeS001G025082F03AtanP6 = N3.frac (550965315821680342136289859823205197990399178633054445954697130066217974111450610712182703317393291560194423525248641) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G025082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F03AtanP6_exact : (q11EdgeS001G025082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G025082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G025082F03AtanP6 = N3.frac (550965315821680342136289859823205197990399178633054445954697130066217974111450610712182703317393291560194423525248641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ce70fa63fab4118b
  have hBridge2 : q11EdgeS001G025082F03AtanP5 = N3.frac (19242886434573292266878501896403943337990410589491878861585543238992809925113201925901970725818049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_185f046d914270d0
  have hBridge3 : q11EdgeS001G025082F03AtanDown = N3.frac (5350902303) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5350902303 : Int) * (5350902303 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (28632155456250703809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F03AtanDown ^ 2) = (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanDown) := pow_two q11EdgeS001G025082F03AtanDown
  have hBridge10 : (q11EdgeS001G025082F03AtanDown ^ 2) = N3.frac (28632155456250703809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19242886434573292266878501896403943337990410589491878861585543238992809925113201925901970725818049 : Int) * (28632155456250703809 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (550965315821680342136289859823205197990399178633054445954697130066217974111450610712182703317393291560194423525248641 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F03AtanP5 * (q11EdgeS001G025082F03AtanDown ^ 2)) = N3.frac (550965315821680342136289859823205197990399178633054445954697130066217974111450610712182703317393291560194423525248641) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (550965315821680342136289859823205197990399178633054445954697130066217974111450610712182703317393291560194423525248641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (550965315821680342136289859823205197990399178633054445954697130066217974111450610712182703317393291560194423525248641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F03AtanP5 * (q11EdgeS001G025082F03AtanDown ^ 2)) = q11EdgeS001G025082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F03AtanDown ^ 2) 5 q11EdgeS001G025082F03AtanP5 q11EdgeS001G025082F03AtanP6 q11EdgeS001G025082F03AtanP5_exact hBridge19
def q11EdgeS001G025082F03AtanSeries : QI := ⟨((4982579967454046582272455704514847790771834183651136439222914761087723243232575950130204435945970787756267829608330599393130021406718148268274515183073 : Rat) / (5005 * 2 ^ 494)), ((4982579967686867562441094588110130773708171310135413562495688148568454611792741527887030947296949480818579117599704160551949173521444089817418742364703 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G025082F03AtanShifted : QI := ⟨((4982579967454046582272455704514847790771834183651136439222914761087723243232575950130204435945970787756267829608330599393130021406718148268274515183073 : Rat) / (5005 * 2 ^ 494)), ((4982579967686867562441094588110130773708171310135413562495688148568454611792741527887030947296949480818579117599704160551949173521444089817418742364703 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G025082F03AtanPositive : QI := ⟨((7574550434060140900604049887786393339224604151801310226880189673541345254760795083510317062383089814381972507908645648016676950145064763173004141257341719780857337757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7574550434064581608410610132499431265542357242736690806314131205915069984759106473034968424379469194933531764370475685684090114821979768331235069554588742755694028899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS001G025082F03AtanValue : QI := ⟨((26651686249 : Rat) / 17179869184), ((852853959969 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3f8668833aa6c499 : q11EdgeS001G025082F03AtanSeries.lo = N3.frac (4982579967454046582272455704514847790771834183651136439222914761087723243232575950130204435945970787756267829608330599393130021406718148268274515183073) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G025082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36cebf83924a79a0 : q11EdgeS001G025082F03AtanSeries.hi = N3.frac (4982579967686867562441094588110130773708171310135413562495688148568454611792741527887030947296949480818579117599704160551949173521444089817418742364703) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G025082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F03AtanSeries_exact : atser q11EdgeS001G025082F03AtanRatio = q11EdgeS001G025082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G025082F03AtanRatio q11EdgeS001G025082F03AtanDown q11EdgeS001G025082F03AtanUp q11EdgeS001G025082F03AtanH0 q11EdgeS001G025082F03AtanP6 q11EdgeS001G025082F03AtanSeries
    q11EdgeS001G025082F03AtanDown_exact q11EdgeS001G025082F03AtanUp_exact q11EdgeS001G025082F03AtanH0_exact q11EdgeS001G025082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F03AtanDown = N3.frac (5350902303) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G025082F03AtanUp = N3.frac (21403609213) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G025082F03AtanH0 = N3.frac (947991041208963329157620528087522193116823744412745391181073179038786703815752381905121027770023991548192197614713757) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2f2755c0c0258d1d
  have hBridge7 : q11EdgeS001G025082F03AtanP6 = N3.frac (550965315821680342136289859823205197990399178633054445954697130066217974111450610712182703317393291560194423525248641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ce70fa63fab4118b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (5350902303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5350902303 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G025082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (5350902303 : Int) * (947991041208963329157620528087522193116823744412745391181073179038786703815752381905121027770023991548192197614713757 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (5072607445628409782232058733743598688712422922023242696223440363730175099773488308013847634988348330740474165703202949017082371 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanH0) = N3.frac (5072607445628409782232058733743598688712422922023242696223440363730175099773488308013847634988348330740474165703202949017082371) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5350902303 : Int) * (550965315821680342136289859823205197990399178633054445954697130066217974111450610712182703317393291560194423525248641 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2948161577303351680066901350803535866768397936836919426783377906938816300172955451530574897337805503766194803969010331774520223 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanP6) = N3.frac (2948161577303351680066901350803535866768397936836919426783377906938816300172955451530574897337805503766194803969010331774520223) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2948161577303351680066901350803535866768397936836919426783377906938816300172955451530574897337805503766194803969010331774520223 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2948161577303351680066901350803535866768397936836919426783377906938816300172955451530574897337805503766194803969010331774520223 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanP6) / (13 : Rat)) = N3.frac (2948161577303351680066901350803535866768397936836919426783377906938816300172955451530574897337805503766194803969010331774520223) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((5072607445628409782232058733743598688712422922023242696223440363730175099773488308013847634988348330740474165703202949017082371 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2948161577303351680066901350803535866768397936836919426783377906938816300172955451530574897337805503766194803969010331774520223 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (4982579967454046582272455704514847790771834183651136439222914761087723243232575950130204435945970787756267829608330599393130021406718148268274515183073 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanH0) - ((q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanP6) / (13 : Rat))) = N3.frac (4982579967454046582272455704514847790771834183651136439222914761087723243232575950130204435945970787756267829608330599393130021406718148268274515183073) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((5072607445628409782232058733743598688712422922023242696223440363730175099773488308013847634988348330740474165703202949017082371 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2948161577303351680066901350803535866768397936836919426783377906938816300172955451530574897337805503766194803969010331774520223 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (4982579967454046582274725788929371371565485697691255161840326427499087671191199151118547324497103963453946372279280709631029991405774286223740895754783 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanH0) + ((q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanP6) / (13 : Rat))) = N3.frac (4982579967454046582274725788929371371565485697691255161840326427499087671191199151118547324497103963453946372279280709631029991405774286223740895754783) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21403609213 : Int) * 274877906944 - (5350902303 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G025082F03AtanUp - q11EdgeS001G025082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((4982579967454046582274725788929371371565485697691255161840326427499087671191199151118547324497103963453946372279280709631029991405774286223740895754783 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (4982579967686867562441094588110130773708171310135413562495688148568454611792741527887030947296949480818579117599704160551949173521444089817418742364703 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanH0) + ((q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G025082F03AtanUp - q11EdgeS001G025082F03AtanDown)) = N3.frac (4982579967686867562441094588110130773708171310135413562495688148568454611792741527887030947296949480818579117599704160551949173521444089817418742364703) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G025082F03AtanSeries.lo = N3.frac (4982579967454046582272455704514847790771834183651136439222914761087723243232575950130204435945970787756267829608330599393130021406718148268274515183073) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3f8668833aa6c499
  have hBridge52 : q11EdgeS001G025082F03AtanSeries.hi = N3.frac (4982579967686867562441094588110130773708171310135413562495688148568454611792741527887030947296949480818579117599704160551949173521444089817418742364703) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_36cebf83924a79a0
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (4982579967454046582272455704514847790771834183651136439222914761087723243232575950130204435945970787756267829608330599393130021406718148268274515183073 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (4982579967454046582272455704514847790771834183651136439222914761087723243232575950130204435945970787756267829608330599393130021406718148268274515183073 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanH0) - ((q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanP6) / (13 : Rat))) = q11EdgeS001G025082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (4982579967686867562441094588110130773708171310135413562495688148568454611792741527887030947296949480818579117599704160551949173521444089817418742364703 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (4982579967686867562441094588110130773708171310135413562495688148568454611792741527887030947296949480818579117599704160551949173521444089817418742364703 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanH0) + ((q11EdgeS001G025082F03AtanDown * q11EdgeS001G025082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G025082F03AtanUp - q11EdgeS001G025082F03AtanDown)) = q11EdgeS001G025082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2147dec8197e59a3 : q11EdgeS001G025082F03AtanShifted.lo = N3.frac (4982579967454046582272455704514847790771834183651136439222914761087723243232575950130204435945970787756267829608330599393130021406718148268274515183073) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G025082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0439e845614fe05 : q11EdgeS001G025082F03AtanShifted.hi = N3.frac (4982579967686867562441094588110130773708171310135413562495688148568454611792741527887030947296949480818579117599704160551949173521444089817418742364703) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G025082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F03AtanShifted_exact : atanS q11EdgeS001G025082F03AtanReduced = q11EdgeS001G025082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G025082F03AtanReduced q11EdgeS001G025082F03AtanRatio q11EdgeS001G025082F03AtanIndex q11EdgeS001G025082F03AtanSeries q11EdgeS001G025082F03AtanShifted
    q11EdgeS001G025082F03AtanIndex_exact q11EdgeS001G025082F03AtanRatio_exact q11EdgeS001G025082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F03AtanSeries.lo = N3.frac (4982579967454046582272455704514847790771834183651136439222914761087723243232575950130204435945970787756267829608330599393130021406718148268274515183073) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3f8668833aa6c499
  have hBridge5 : q11EdgeS001G025082F03AtanSeries.hi = N3.frac (4982579967686867562441094588110130773708171310135413562495688148568454611792741527887030947296949480818579117599704160551949173521444089817418742364703) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_36cebf83924a79a0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (4982579967454046582272455704514847790771834183651136439222914761087723243232575950130204435945970787756267829608330599393130021406718148268274515183073 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (4982579967454046582272455704514847790771834183651136439222914761087723243232575950130204435945970787756267829608330599393130021406718148268274515183073 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G025082F03AtanSeries.lo) = N3.frac (4982579967454046582272455704514847790771834183651136439222914761087723243232575950130204435945970787756267829608330599393130021406718148268274515183073) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (4982579967686867562441094588110130773708171310135413562495688148568454611792741527887030947296949480818579117599704160551949173521444089817418742364703 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (4982579967686867562441094588110130773708171310135413562495688148568454611792741527887030947296949480818579117599704160551949173521444089817418742364703 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G025082F03AtanSeries.hi) = N3.frac (4982579967686867562441094588110130773708171310135413562495688148568454611792741527887030947296949480818579117599704160551949173521444089817418742364703) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G025082F03AtanShifted.lo = N3.frac (4982579967454046582272455704514847790771834183651136439222914761087723243232575950130204435945970787756267829608330599393130021406718148268274515183073) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2147dec8197e59a3
  have hBridge17 : q11EdgeS001G025082F03AtanShifted.hi = N3.frac (4982579967686867562441094588110130773708171310135413562495688148568454611792741527887030947296949480818579117599704160551949173521444089817418742364703) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e0439e845614fe05
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (4982579967454046582272455704514847790771834183651136439222914761087723243232575950130204435945970787756267829608330599393130021406718148268274515183073 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (4982579967454046582272455704514847790771834183651136439222914761087723243232575950130204435945970787756267829608330599393130021406718148268274515183073 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G025082F03AtanSeries.lo) = q11EdgeS001G025082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (4982579967686867562441094588110130773708171310135413562495688148568454611792741527887030947296949480818579117599704160551949173521444089817418742364703 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (4982579967686867562441094588110130773708171310135413562495688148568454611792741527887030947296949480818579117599704160551949173521444089817418742364703 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G025082F03AtanSeries.hi) = q11EdgeS001G025082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G025082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_020cd081f61338e3 : q11EdgeS001G025082F03AtanPositive.lo = N3.frac (7574550434060140900604049887786393339224604151801310226880189673541345254760795083510317062383089814381972507908645648016676950145064763173004141257341719780857337757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G025082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f2f0029e03314c4 : q11EdgeS001G025082F03AtanPositive.hi = N3.frac (7574550434064581608410610132499431265542357242736690806314131205915069984759106473034968424379469194933531764370475685684090114821979768331235069554588742755694028899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G025082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F03AtanPositive_exact : atanP q11EdgeS001G025082F03AtanMagnitude = q11EdgeS001G025082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G025082F03AtanMagnitude q11EdgeS001G025082F03AtanReduced q11EdgeS001G025082F03AtanShifted q11EdgeS001G025082F03AtanPositive
    q11EdgeS001G025082F03AtanReduced_exact q11EdgeS001G025082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F03AtanMagnitude = N3.frac (7393585771230967748829) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (1 : Int) * 143927009525000000000 < (7393585771230967748829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7249658761705967748828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G025082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G025082F03AtanShifted.lo = N3.frac (4982579967454046582272455704514847790771834183651136439222914761087723243232575950130204435945970787756267829608330599393130021406718148268274515183073) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2147dec8197e59a3
  have hBridge24 : q11EdgeS001G025082F03AtanShifted.hi = N3.frac (4982579967686867562441094588110130773708171310135413562495688148568454611792741527887030947296949480818579117599704160551949173521444089817418742364703) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e0439e845614fe05
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (4982579967686867562441094588110130773708171310135413562495688148568454611792741527887030947296949480818579117599704160551949173521444089817418742364703 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7574550434060140900604049887786393339224604151801310226880189673541345254760795083510317062383089814381972507908645648016676950145064763173004141257341719780857337757 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082F03AtanShifted.hi) = N3.frac (7574550434060140900604049887786393339224604151801310226880189673541345254760795083510317062383089814381972507908645648016676950145064763173004141257341719780857337757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (4982579967454046582272455704514847790771834183651136439222914761087723243232575950130204435945970787756267829608330599393130021406718148268274515183073 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7574550434064581608410610132499431265542357242736690806314131205915069984759106473034968424379469194933531764370475685684090114821979768331235069554588742755694028899 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082F03AtanShifted.lo) = N3.frac (7574550434064581608410610132499431265542357242736690806314131205915069984759106473034968424379469194933531764370475685684090114821979768331235069554588742755694028899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G025082F03AtanPositive.lo = N3.frac (7574550434060140900604049887786393339224604151801310226880189673541345254760795083510317062383089814381972507908645648016676950145064763173004141257341719780857337757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_020cd081f61338e3
  have hBridge46 : q11EdgeS001G025082F03AtanPositive.hi = N3.frac (7574550434064581608410610132499431265542357242736690806314131205915069984759106473034968424379469194933531764370475685684090114821979768331235069554588742755694028899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8f2f0029e03314c4
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7574550434060140900604049887786393339224604151801310226880189673541345254760795083510317062383089814381972507908645648016676950145064763173004141257341719780857337757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7574550434060140900604049887786393339224604151801310226880189673541345254760795083510317062383089814381972507908645648016676950145064763173004141257341719780857337757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082F03AtanShifted.hi) = q11EdgeS001G025082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7574550434064581608410610132499431265542357242736690806314131205915069984759106473034968424379469194933531764370475685684090114821979768331235069554588742755694028899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7574550434064581608410610132499431265542357242736690806314131205915069984759106473034968424379469194933531764370475685684090114821979768331235069554588742755694028899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082F03AtanShifted.lo) = q11EdgeS001G025082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G025082F03AtanValue_exact : atanI q11EdgeS001G025082F03AtanArgument = q11EdgeS001G025082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G025082F03AtanArgument q11EdgeS001G025082F03AtanMagnitude q11EdgeS001G025082F03AtanPositive q11EdgeS001G025082F03AtanValue
    q11EdgeS001G025082F03AtanMagnitude_exact q11EdgeS001G025082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F03AtanArgument = N3.frac (7393585771230967748829) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (0 : Int) * 143927009525000000000 ≤ (7393585771230967748829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7393585771230967748829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G025082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082F03AtanPositive.lo = N3.frac (7574550434060140900604049887786393339224604151801310226880189673541345254760795083510317062383089814381972507908645648016676950145064763173004141257341719780857337757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_020cd081f61338e3
  have hBridge10 : q11EdgeS001G025082F03AtanPositive.hi = N3.frac (7574550434064581608410610132499431265542357242736690806314131205915069984759106473034968424379469194933531764370475685684090114821979768331235069554588742755694028899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8f2f0029e03314c4
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1705707919936 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7574550434060140900604049887786393339224604151801310226880189673541345254760795083510317062383089814381972507908645648016676950145064763173004141257341719780857337757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4502157036909023568331624931535379350222131369589940617395726380956932375358248092624240765133661061350879554284867699871296926085014099859552244525709442032894738432 rfl
  have hInt13 : (7574550434060140900604049887786393339224604151801310226880189673541345254760795083510317062383089814381972507908645648016676950145064763173004141257341719780857337757 : Int) * 1099511627776 < ((1705707919936 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 380452805069583031063654485687994824862785412921990823244923801207125609889541572595175499189081849791287255172207346251114673375872733877317233874290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS001G025082F03AtanPositive.lo) = N3.frac (1705707919936) 1099511627776 := root129_rdn_cert (1705707919936 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1705707919938 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7574550434064581608410610132499431265542357242736690806314131205915069984759106473034968424379469194933531764370475685684090114821979768331235069554588742755694028899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4502157063799062164777573889968255996352865910549132100600955251382328017680272334939342229498392917475703872376635458795247778150051682736296976758469607343075098623 rfl
  have hInt17 : (7574550434064581608410610132499431265542357242736690806314131205915069984759106473034968424379469194933531764370475685684090114821979768331235069554588742755694028899 : Int) * 1099511627776 ≤ (1705707919938 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 380452778179544434617705527255118178732050871962799340039694930781729967567517330280074034824349993666462937080439587327163821310835151000572501641530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS001G025082F03AtanPositive.hi) = N3.frac (1705707919938) 1099511627776 := root129_rup_cert (1705707919938 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G025082F03AtanValue.lo = N3.frac (26651686249) (17179869184) := rfl
  have hBridge20 : q11EdgeS001G025082F03AtanValue.hi = N3.frac (852853959969) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705707919936 : Int) * 17179869184 = (26651686249 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G025082F03AtanPositive.lo) = q11EdgeS001G025082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1705707919938 : Int) * 549755813888 = (852853959969 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G025082F03AtanPositive.hi) = q11EdgeS001G025082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G025082F03 : EV := ⟨⟨((5224247599629 : Rat) / 1099511627776), ((5224247599637 : Rat) / 1099511627776)⟩, ⟨((3903560541181 : Rat) / 2199023255552), ((3903560541183 : Rat) / 2199023255552)⟩, ⟨((26651686249 : Rat) / 17179869184), ((852853959969 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G025082F03AtU_exact : edge q11EdgeS001G025082F03U q11EdgeS001G025082Y = q11EdgeS001G025082F03 := by
  refine q11Edge082_exact q11EdgeS001G025082F03U q11EdgeS001G025082Y q11EdgeS001G025082F03LogArgument q11EdgeS001G025082F03AtanArgument q11EdgeS001G025082F03LogValue q11EdgeS001G025082F03AtanValue q11EdgeS001G025082F03
    q11EdgeS001G025082F03LogArgument_exact q11EdgeS001G025082F03AtanArgument_exact q11EdgeS001G025082F03LogValue_exact q11EdgeS001G025082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F03U = N3.frac (7393585771230967748829) (1253160120374639605000) := rfl
  have hBridge5 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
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
  have hInt17 : 0 < (1253160120374639605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253160120374639604999 rfl
  have hInt18 : (0 : Int) * 1253160120374639605000 ≤ (7393585771230967748829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7393585771230967748829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G025082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250632024074927921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250632024074927920 rfl
  have hInt22 : (0 : Int) * 250632024074927921 ≤ (28785401905000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28785401905000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G025082F03LogValue.lo = N3.frac (3903560541181) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G025082F03LogValue.hi = N3.frac (3903560541183) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3903560541181 : Int) * (2199023255552 : Int) = (3903560541181 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F03LogValue.lo) = N3.frac (3903560541181) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3903560541183 : Int) * (2199023255552 : Int) = (3903560541183 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F03LogValue.hi) = N3.frac (3903560541183) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G025082F03AtanValue.lo = N3.frac (26651686249) (17179869184) := rfl
  have hBridge37 : q11EdgeS001G025082F03AtanValue.hi = N3.frac (852853959969) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3903560541181 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1704537285629 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F03LogValue.lo) - (1 : Rat)) = N3.frac (1704537285629) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7393585771230967748829 : Int) * (1704537285629 : Int) * (2755728247634176190085815336960000 : Int) = (12602642621559230324615824303278441 : Int) * 1253160120374639605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F03LogValue.lo) - (1 : Rat))) = N3.frac (12602642621559230324615824303278441) (2755728247634176190085815336960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (67278521670756254640766976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28785401905000000 : Int) * (26651686249 : Int) * (67278521670756254640766976 : Int) = (11987179689428545380390625 : Int) * 250632024074927921 * 17179869184 := rfl
  have hBridge52 : (q11EdgeS001G025082Y * q11EdgeS001G025082F03AtanValue.lo) = N3.frac (11987179689428545380390625) (67278521670756254640766976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (67278521670756254640766976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12602642621559230324615824303278441 : Int) * 67278521670756254640766976 + (11987179689428545380390625 : Int) * 2755728247634176190085815336960000) * (2755728247634176190085815336960000 : Int) = (13093637501638223543396624303278441 : Int) * 2755728247634176190085815336960000 * 67278521670756254640766976 := rfl
  have hBridge57 : ((q11EdgeS001G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F03AtanValue.lo)) = N3.frac (13093637501638223543396624303278441) (2755728247634176190085815336960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3903560541183 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1704537285631 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F03LogValue.hi) - (1 : Rat)) = N3.frac (1704537285631) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7393585771230967748829 : Int) * (1704537285631 : Int) * (2755728247634176190085815336960000 : Int) = (12602642621574017496158286238776099 : Int) * 1253160120374639605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F03LogValue.hi) - (1 : Rat))) = N3.frac (12602642621574017496158286238776099) (2755728247634176190085815336960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152912693464200148504543232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28785401905000000 : Int) * (852853959969 : Int) * (2152912693464200148504543232 : Int) = (383589750062163224077265625 : Int) * 250632024074927921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G025082Y * q11EdgeS001G025082F03AtanValue.hi) = N3.frac (383589750062163224077265625) (2152912693464200148504543232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152912693464200148504543232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12602642621574017496158286238776099 : Int) * 2152912693464200148504543232 + (383589750062163224077265625 : Int) * 2755728247634176190085815336960000) * (2755728247634176190085815336960000 : Int) = (13093637501653586422977186238776099 : Int) * 2755728247634176190085815336960000 * 2152912693464200148504543232 := rfl
  have hBridge77 : ((q11EdgeS001G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F03AtanValue.hi)) = N3.frac (13093637501653586422977186238776099) (2755728247634176190085815336960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2755728247634176190085815336960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5224247599629 : Int) * 2755728247634176190085815336960000 ≤ (13093637501638223543396624303278441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2445575700303762046566751289737216 rfl
  have hInt80 : (13093637501638223543396624303278441 : Int) * 1099511627776 < ((5224247599629 : Int)+1) * 2755728247634176190085815336960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310152547330414143519064047222783 rfl
  have hBridge81 : (rdn ((q11EdgeS001G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F03AtanValue.lo))) = N3.frac (5224247599629) 1099511627776 := root129_rdn_cert (5224247599629 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2755728247634176190085815336960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5224247599637 : Int)-1) * 2755728247634176190085815336960000 < (13093637501653586422977186238776099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47142701814854543781108146765823 rfl
  have hInt84 : (13093637501653586422977186238776099 : Int) * 1099511627776 ≤ (5224247599637 : Int) * 2755728247634176190085815336960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2708585545819321646304707190194176 rfl
  have hBridge85 : (rup ((q11EdgeS001G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F03AtanValue.hi))) = N3.frac (5224247599637) 1099511627776 := root129_rup_cert (5224247599637 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G025082F03.g.lo = N3.frac (5224247599629) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5224247599629 : Int) * 1099511627776 = (5224247599629 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F03AtanValue.lo))) = q11EdgeS001G025082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G025082F03.g.hi = N3.frac (5224247599637) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5224247599637 : Int) * 1099511627776 = (5224247599637 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F03AtanValue.hi))) = q11EdgeS001G025082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G025082F03.l.lo = N3.frac (3903560541181) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3903560541181 : Int) * 2199023255552 = (3903560541181 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F03LogValue.lo) = q11EdgeS001G025082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G025082F03.l.hi = N3.frac (3903560541183) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3903560541183 : Int) * 2199023255552 = (3903560541183 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F03LogValue.hi) = q11EdgeS001G025082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G025082F03.a.lo = N3.frac (26651686249) (17179869184) := rfl
  have hInt107 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (26651686249 : Int) * 17179869184 = (26651686249 : Int) * 17179869184 := rfl
  have hBridge110 : q11EdgeS001G025082F03AtanValue.lo = q11EdgeS001G025082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G025082F03.a.hi = N3.frac (852853959969) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (852853959969 : Int) * 549755813888 = (852853959969 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G025082F03AtanValue.hi = q11EdgeS001G025082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G025082F03_exact : edge (q11EdgeS001G025082X + frequencyEdge 3) q11EdgeS001G025082Y = q11EdgeS001G025082F03 := by
  rw [q11EdgeS001G025082F03U_exact]
  exact q11EdgeS001G025082F03AtU_exact

end Li2Lean.P0.Q11Data
end
