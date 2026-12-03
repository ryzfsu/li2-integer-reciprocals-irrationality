/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G028.Coordinates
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
def q11EdgeS003G028082F04U : Rat := ((1408436051132366369941 : Rat) / 206243057412379045000)
def q11EdgeS003G028082F04LogArgument : Rat := ((1990239953604585125724235141873357668343481 : Rat) / 42536198730805878937137606755112025000000)
def q11EdgeS003G028082F04AtanArgument : Rat := ((1408436051132366369941 : Rat) / 80918746130000000000)
theorem q11EdgeS003G028082F04U_exact : q11EdgeS003G028082X + frequencyEdge 4 = q11EdgeS003G028082F04U := by
  have hBridge1 : q11EdgeS003G028082X = N3.frac (480342292776660667441) (206243057412379045000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480342292776660667441 : Int) * 2 + (9 : Int) * 206243057412379045000) * (206243057412379045000 : Int) = (1408436051132366369941 : Int) * 206243057412379045000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G028082X + frequencyEdge 4) = N3.frac (1408436051132366369941) (206243057412379045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G028082F04U = N3.frac (1408436051132366369941) (206243057412379045000) := rfl
  have hInt9 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1408436051132366369941 : Int) * 206243057412379045000 = (1408436051132366369941 : Int) * 206243057412379045000 := rfl
  have hBridge12 : (q11EdgeS003G028082X + frequencyEdge 4) = q11EdgeS003G028082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G028082F04LogArgument_exact : q11EdgeS003G028082F04U ^ 2 + q11EdgeS003G028082Y ^ 2 = q11EdgeS003G028082F04LogArgument := by
  have hBridge1 : q11EdgeS003G028082F04U = N3.frac (1408436051132366369941) (206243057412379045000) := rfl
  have hInt2 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1408436051132366369941 : Int) * (1408436051132366369941 : Int) * (42536198730805878937137606755112025000000 : Int) = (1983692110129333735747335141873357668343481 : Int) * 206243057412379045000 * 206243057412379045000 := rfl
  have hBridge6 : (q11EdgeS003G028082F04U * q11EdgeS003G028082F04U) = N3.frac (1983692110129333735747335141873357668343481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F04U ^ 2) = (q11EdgeS003G028082F04U * q11EdgeS003G028082F04U) := pow_two q11EdgeS003G028082F04U
  have hBridge8 : (q11EdgeS003G028082F04U ^ 2) = N3.frac (1983692110129333735747335141873357668343481) (42536198730805878937137606755112025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt10 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1701447949232235157485504270204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16183749226000000 : Int) * (16183749226000000 : Int) * (1701447949232235157485504270204481 : Int) = (261913739010055599076000000000000 : Int) * 41248611482475809 * 41248611482475809 := rfl
  have hBridge14 : (q11EdgeS003G028082Y * q11EdgeS003G028082Y) = N3.frac (261913739010055599076000000000000) (1701447949232235157485504270204481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G028082Y ^ 2) = (q11EdgeS003G028082Y * q11EdgeS003G028082Y) := pow_two q11EdgeS003G028082Y
  have hBridge16 : (q11EdgeS003G028082Y ^ 2) = N3.frac (261913739010055599076000000000000) (1701447949232235157485504270204481) := hBridge15.trans hBridge14
  have hInt17 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1701447949232235157485504270204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1983692110129333735747335141873357668343481 : Int) * 1701447949232235157485504270204481 + (261913739010055599076000000000000 : Int) * 42536198730805878937137606755112025000000) * (42536198730805878937137606755112025000000 : Int) = (1990239953604585125724235141873357668343481 : Int) * 42536198730805878937137606755112025000000 * 1701447949232235157485504270204481 := rfl
  have hBridge21 : ((q11EdgeS003G028082F04U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = N3.frac (1990239953604585125724235141873357668343481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G028082F04LogArgument = N3.frac (1990239953604585125724235141873357668343481) (42536198730805878937137606755112025000000) := rfl
  have hInt23 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1990239953604585125724235141873357668343481 : Int) * 42536198730805878937137606755112025000000 = (1990239953604585125724235141873357668343481 : Int) * 42536198730805878937137606755112025000000 := rfl
  have hBridge26 : ((q11EdgeS003G028082F04U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = q11EdgeS003G028082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G028082F04AtanArgument_exact : q11EdgeS003G028082F04U / q11EdgeS003G028082Y = q11EdgeS003G028082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G028082F04U = N3.frac (1408436051132366369941) (206243057412379045000) := rfl
  have hBridge2 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16183749226000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1408436051132366369941 : Int) * 41248611482475809 * (80918746130000000000 : Int) = (1408436051132366369941 : Int) * 206243057412379045000 * (16183749226000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G028082F04U / q11EdgeS003G028082Y) = N3.frac (1408436051132366369941) (80918746130000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G028082F04AtanArgument = N3.frac (1408436051132366369941) (80918746130000000000) := rfl
  have hInt10 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1408436051132366369941 : Int) * 80918746130000000000 = (1408436051132366369941 : Int) * 80918746130000000000 := rfl
  have hBridge13 : (q11EdgeS003G028082F04U / q11EdgeS003G028082Y) = q11EdgeS003G028082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G028082F04LogK : Int := 6
def q11EdgeS003G028082F04LogDown : Rat := ((803834453193 : Rat) / 1099511627776)
def q11EdgeS003G028082F04LogUp : Rat := ((401917226597 : Rat) / 549755813888)
def q11EdgeS003G028082F04LogY : Rat := ((-295677174583 : Rat) / 1903346080969)
theorem q11EdgeS003G028082F04LogK_exact : logRed q11EdgeS003G028082F04LogArgument = q11EdgeS003G028082F04LogK := by
  have hBridge1 : q11EdgeS003G028082F04LogArgument = N3.frac (1990239953604585125724235141873357668343481) (42536198730805878937137606755112025000000) := rfl
  have hInt2 : (42536198730805878937137606755112025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6280997510970885505610146683575868334921 : Int) * 1990239953604585125724235141873357668343481 + (-293883623074477186624063237287262681329751 : Int) * 42536198730805878937137606755112025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G028082F04LogArgument.num = (1990239953604585125724235141873357668343481 : Int) ∧ q11EdgeS003G028082F04LogArgument.den = (42536198730805878937137606755112025000000 : Nat) := N3.canonical hInt2 (6280997510970885505610146683575868334921) (-293883623074477186624063237287262681329751) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1990239953604585125724235141873357668343481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1990239953604585125724235141873357668343481 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1990239953604585125724235141873357668343481 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 42536198730805878937137606755112025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (42536198730805878937137606755112025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 42536198730805878937137606755112025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2722316718771576251976806832327169600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1990239953604585125724235141873357668343481 : Int) * 1 * (2722316718771576251976806832327169600000000 : Int) = (1990239953604585125724235141873357668343481 : Int) * 42536198730805878937137606755112025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS003G028082F04LogArgument / pow2z (6 : Int)) = N3.frac (1990239953604585125724235141873357668343481) (2722316718771576251976806832327169600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2722316718771576251976806832327169600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2722316718771576251976806832327169599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1990239953604585125724235141873357668343481 : Int) * 3 ≤ (4 : Int) * 2722316718771576251976806832327169600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4918547014272549630734521903688605394969557 rfl
  have hBridge42 : (q11EdgeS003G028082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2722316718771576251976806832327169600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2722316718771576251976806832327169599999999 rfl
  have hInt45 : (2 : Int) * 2722316718771576251976806832327169600000000 ≤ (1990239953604585125724235141873357668343481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 526086423270602873219091760965733805030443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G028082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS003G028082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G028082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1990239953604585125724235141873357668343481 : Int) - (Nat.log2 42536198730805878937137606755112025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G028082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS003G028082F04LogDown_exact : rdn (q11EdgeS003G028082F04LogArgument / pow2z q11EdgeS003G028082F04LogK) = q11EdgeS003G028082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G028082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G028082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F04LogArgument = N3.frac (1990239953604585125724235141873357668343481) (42536198730805878937137606755112025000000) := rfl
  have hInt10 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2722316718771576251976806832327169600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1990239953604585125724235141873357668343481 : Int) * 1 * (2722316718771576251976806832327169600000000 : Int) = (1990239953604585125724235141873357668343481 : Int) * 42536198730805878937137606755112025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F04LogArgument / pow2z q11EdgeS003G028082F04LogK) = N3.frac (1990239953604585125724235141873357668343481) (2722316718771576251976806832327169600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2722316718771576251976806832327169600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (803834453193 : Int) * 2722316718771576251976806832327169600000000 ≤ (1990239953604585125724235141873357668343481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 696155063730486351860976873620206988128256 rfl
  have hInt18 : (1990239953604585125724235141873357668343481 : Int) * 1099511627776 < ((803834453193 : Int)+1) * 2722316718771576251976806832327169600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2026161655041089900115829958706962611871743 rfl
  have hBridge19 : (rdn (q11EdgeS003G028082F04LogArgument / pow2z q11EdgeS003G028082F04LogK)) = N3.frac (803834453193) 1099511627776 := root129_rdn_cert (803834453193 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082F04LogDown = N3.frac (803834453193) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (803834453193 : Int) * 1099511627776 = (803834453193 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G028082F04LogArgument / pow2z q11EdgeS003G028082F04LogK)) = q11EdgeS003G028082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082F04LogUp_exact : rup (q11EdgeS003G028082F04LogArgument / pow2z q11EdgeS003G028082F04LogK) = q11EdgeS003G028082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G028082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G028082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F04LogArgument = N3.frac (1990239953604585125724235141873357668343481) (42536198730805878937137606755112025000000) := rfl
  have hInt10 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2722316718771576251976806832327169600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1990239953604585125724235141873357668343481 : Int) * 1 * (2722316718771576251976806832327169600000000 : Int) = (1990239953604585125724235141873357668343481 : Int) * 42536198730805878937137606755112025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F04LogArgument / pow2z q11EdgeS003G028082F04LogK) = N3.frac (1990239953604585125724235141873357668343481) (2722316718771576251976806832327169600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2722316718771576251976806832327169600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((803834453194 : Int)-1) * 2722316718771576251976806832327169600000000 < (1990239953604585125724235141873357668343481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 696155063730486351860976873620206988128255 rfl
  have hInt18 : (1990239953604585125724235141873357668343481 : Int) * 1099511627776 ≤ (803834453194 : Int) * 2722316718771576251976806832327169600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2026161655041089900115829958706962611871744 rfl
  have hBridge19 : (rup (q11EdgeS003G028082F04LogArgument / pow2z q11EdgeS003G028082F04LogK)) = N3.frac (803834453194) 1099511627776 := root129_rup_cert (803834453194 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082F04LogUp = N3.frac (401917226597) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (803834453194 : Int) * 549755813888 = (401917226597 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G028082F04LogArgument / pow2z q11EdgeS003G028082F04LogK)) = q11EdgeS003G028082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082F04LogY_exact : logCoordinate q11EdgeS003G028082F04LogDown = q11EdgeS003G028082F04LogY := by
  have hBridge1 : q11EdgeS003G028082F04LogDown = N3.frac (803834453193) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((803834453193 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-295677174583 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G028082F04LogDown - (1 : Rat)) = N3.frac (-295677174583) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((803834453193 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1903346080969 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G028082F04LogDown + (1 : Rat)) = N3.frac (1903346080969) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-295677174583 : Int) * 1099511627776 * (1903346080969 : Int) = (-295677174583 : Int) * 1099511627776 * (1903346080969 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G028082F04LogDown - (1 : Rat)) / (q11EdgeS003G028082F04LogDown + (1 : Rat))) = N3.frac (-295677174583) (1903346080969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G028082F04LogDown = ((q11EdgeS003G028082F04LogDown - (1 : Rat)) / (q11EdgeS003G028082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G028082F04LogDown = N3.frac (-295677174583) (1903346080969) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G028082F04LogY = N3.frac (-295677174583) (1903346080969) := rfl
  have hInt23 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-295677174583 : Int) * 1903346080969 = (-295677174583 : Int) * 1903346080969 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G028082F04LogDown = q11EdgeS003G028082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G028082F04LogH0 : Rat := ((311396282124214171446630974789743242584967989782152089789304191985727298273899459981963560494590908719540573358969029696722804 : Rat) / 308875044592387683115500105063690573106935797416427009998860939957423731004177816421399196724227379088887662122718691593046495)
def q11EdgeS003G028082F04LogH1 : Rat := ((28838865026660927322326461727829107660763946199975854507683538445763757944030954511886731822825371781 : Rat) / 85260386426779578531503857958029320164724422737818770687120643668193252538732697883621444299319173295)
def q11EdgeS003G028082F04LogH2 : Rat := ((4789662660728611869203906869413501291258820770544463460074800963245334666144 : Rat) / 23534868293542074853828720086797245674530162970256158917279891020775263252095)
def q11EdgeS003G028082F04LogH3 : Rat := ((1324159153465834017870110936783492543465022571373135 : Rat) / 9095033090168586466969996565127099536532907133188053)
def q11EdgeS003G028082F04LogH4 : Rat := ((40636814267465034894783572 : Rat) / 358649904090065059293917139)
def q11EdgeS003G028082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082F04LogP1 : Rat := ((87424991569385861223889 : Rat) / 3622726303940051103978961)
def q11EdgeS003G028082F04LogP2 : Rat := ((7643129150907188910251748581667783116984284321 : Rat) / 13124145873259143530981236024714429345646330639521)
def q11EdgeS003G028082F04LogP3 : Rat := ((668200501581788306348760158707371914848096248131244856859879813344369 : Rat) / 47545188471802171421876202195549991261677096909608401853090688930859117681)
def q11EdgeS003G028082F04LogP4 : Rat := ((58417423217447246509826738564916132657458748815844605526275195665553843360783464096566431041 : Rat) / 172243204902585007134351228198039030635806914621856102398223522562006570785318581583073624847109441)
def q11EdgeS003G028082F04LogP5 : Rat := ((5107142732290571398242993173405134885778412454614351086571352217998477059478974527795154140050059106093072980338449 : Rat) / 623989989075530672960606272855940551731183429124094969694668565570552991927631952366463023685307836543207398227714528470801)
def q11EdgeS003G028082F04LogP6 : Rat := ((446491910314153476894843670958369651780594264199527827340099390951214265939351846717365753812889556613301702953794469028874871764584008161 : Rat) / 2260544946819190100719951650624331552040024347244247058289602552456700420022867544342263331512280223441815802310715472698311295613206025849806817761)
theorem q11EdgeS003G028082F04LogH6_exact : hsum (q11EdgeS003G028082F04LogY ^ 2) 6 0 = q11EdgeS003G028082F04LogH6 := by
  have hBridge1 : q11EdgeS003G028082F04LogY = N3.frac (-295677174583) (1903346080969) := rfl
  have hInt2 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-295677174583 : Int) * (-295677174583 : Int) * (3622726303940051103978961 : Int) = (87424991569385861223889 : Int) * 1903346080969 * 1903346080969 := rfl
  have hBridge6 : (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) = N3.frac (87424991569385861223889) (3622726303940051103978961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F04LogY ^ 2) = (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) := pow_two q11EdgeS003G028082F04LogY
  have hBridge8 : (q11EdgeS003G028082F04LogY ^ 2) = N3.frac (87424991569385861223889) (3622726303940051103978961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G028082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G028082F04LogH5_exact : hsum (q11EdgeS003G028082F04LogY ^ 2) 5 1 = q11EdgeS003G028082F04LogH5 := by
  have hBridge1 : q11EdgeS003G028082F04LogY = N3.frac (-295677174583) (1903346080969) := rfl
  have hInt2 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-295677174583 : Int) * (-295677174583 : Int) * (3622726303940051103978961 : Int) = (87424991569385861223889 : Int) * 1903346080969 * 1903346080969 := rfl
  have hBridge6 : (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) = N3.frac (87424991569385861223889) (3622726303940051103978961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F04LogY ^ 2) = (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) := pow_two q11EdgeS003G028082F04LogY
  have hBridge8 : (q11EdgeS003G028082F04LogY ^ 2) = N3.frac (87424991569385861223889) (3622726303940051103978961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87424991569385861223889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3622726303940051103978961 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G028082F04LogY ^ 2) * q11EdgeS003G028082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082F04LogY ^ 2) * q11EdgeS003G028082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082F04LogY ^ 2) * q11EdgeS003G028082F04LogH6)) = q11EdgeS003G028082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F04LogY ^ 2) 5 0 q11EdgeS003G028082F04LogH6 q11EdgeS003G028082F04LogH5 q11EdgeS003G028082F04LogH6_exact hBridge32
theorem q11EdgeS003G028082F04LogH4_exact : hsum (q11EdgeS003G028082F04LogY ^ 2) 4 2 = q11EdgeS003G028082F04LogH4 := by
  have hBridge1 : q11EdgeS003G028082F04LogY = N3.frac (-295677174583) (1903346080969) := rfl
  have hInt2 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-295677174583 : Int) * (-295677174583 : Int) * (3622726303940051103978961 : Int) = (87424991569385861223889 : Int) * 1903346080969 * 1903346080969 := rfl
  have hBridge6 : (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) = N3.frac (87424991569385861223889) (3622726303940051103978961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F04LogY ^ 2) = (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) := pow_two q11EdgeS003G028082F04LogY
  have hBridge8 : (q11EdgeS003G028082F04LogY ^ 2) = N3.frac (87424991569385861223889) (3622726303940051103978961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F04LogH4 = N3.frac (40636814267465034894783572) (358649904090065059293917139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39849989343340562143768571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87424991569385861223889 : Int) * (1 : Int) * (39849989343340562143768571 : Int) = (87424991569385861223889 : Int) * 3622726303940051103978961 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G028082F04LogY ^ 2) * q11EdgeS003G028082F04LogH5) = N3.frac (87424991569385861223889) (39849989343340562143768571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39849989343340562143768571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (358649904090065059293917139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39849989343340562143768571 + (87424991569385861223889 : Int) * 9) * (358649904090065059293917139 : Int) = (40636814267465034894783572 : Int) * 9 * 39849989343340562143768571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082F04LogY ^ 2) * q11EdgeS003G028082F04LogH5)) = N3.frac (40636814267465034894783572) (358649904090065059293917139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (358649904090065059293917139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (358649904090065059293917139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40636814267465034894783572 : Int) * 358649904090065059293917139 = (40636814267465034894783572 : Int) * 358649904090065059293917139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082F04LogY ^ 2) * q11EdgeS003G028082F04LogH5)) = q11EdgeS003G028082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F04LogY ^ 2) 4 1 q11EdgeS003G028082F04LogH5 q11EdgeS003G028082F04LogH4 q11EdgeS003G028082F04LogH5_exact hBridge32
theorem q11EdgeS003G028082F04LogH3_exact : hsum (q11EdgeS003G028082F04LogY ^ 2) 3 3 = q11EdgeS003G028082F04LogH3 := by
  have hBridge1 : q11EdgeS003G028082F04LogY = N3.frac (-295677174583) (1903346080969) := rfl
  have hInt2 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-295677174583 : Int) * (-295677174583 : Int) * (3622726303940051103978961 : Int) = (87424991569385861223889 : Int) * 1903346080969 * 1903346080969 := rfl
  have hBridge6 : (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) = N3.frac (87424991569385861223889) (3622726303940051103978961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F04LogY ^ 2) = (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) := pow_two q11EdgeS003G028082F04LogY
  have hBridge8 : (q11EdgeS003G028082F04LogY ^ 2) = N3.frac (87424991569385861223889) (3622726303940051103978961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F04LogH3 = N3.frac (1324159153465834017870110936783492543465022571373135) (9095033090168586466969996565127099536532907133188053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F04LogH4 = N3.frac (40636814267465034894783572) (358649904090065059293917139) := rfl
  have hInt19 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (358649904090065059293917139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1299290441452655209567142366446728505218986733312579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87424991569385861223889 : Int) * (40636814267465034894783572 : Int) * (1299290441452655209567142366446728505218986733312579 : Int) = (3552673144739829757566938619537719749433691151508 : Int) * 3622726303940051103978961 * 358649904090065059293917139 := rfl
  have hBridge23 : ((q11EdgeS003G028082F04LogY ^ 2) * q11EdgeS003G028082F04LogH4) = N3.frac (3552673144739829757566938619537719749433691151508) (1299290441452655209567142366446728505218986733312579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1299290441452655209567142366446728505218986733312579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9095033090168586466969996565127099536532907133188053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1299290441452655209567142366446728505218986733312579 + (3552673144739829757566938619537719749433691151508 : Int) * 7) * (9095033090168586466969996565127099536532907133188053 : Int) = (1324159153465834017870110936783492543465022571373135 : Int) * 7 * 1299290441452655209567142366446728505218986733312579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082F04LogY ^ 2) * q11EdgeS003G028082F04LogH4)) = N3.frac (1324159153465834017870110936783492543465022571373135) (9095033090168586466969996565127099536532907133188053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9095033090168586466969996565127099536532907133188053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9095033090168586466969996565127099536532907133188053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1324159153465834017870110936783492543465022571373135 : Int) * 9095033090168586466969996565127099536532907133188053 = (1324159153465834017870110936783492543465022571373135 : Int) * 9095033090168586466969996565127099536532907133188053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082F04LogY ^ 2) * q11EdgeS003G028082F04LogH4)) = q11EdgeS003G028082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F04LogY ^ 2) 3 2 q11EdgeS003G028082F04LogH4 q11EdgeS003G028082F04LogH3 q11EdgeS003G028082F04LogH4_exact hBridge32
theorem q11EdgeS003G028082F04LogH2_exact : hsum (q11EdgeS003G028082F04LogY ^ 2) 2 4 = q11EdgeS003G028082F04LogH2 := by
  have hBridge1 : q11EdgeS003G028082F04LogY = N3.frac (-295677174583) (1903346080969) := rfl
  have hInt2 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-295677174583 : Int) * (-295677174583 : Int) * (3622726303940051103978961 : Int) = (87424991569385861223889 : Int) * 1903346080969 * 1903346080969 := rfl
  have hBridge6 : (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) = N3.frac (87424991569385861223889) (3622726303940051103978961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F04LogY ^ 2) = (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) := pow_two q11EdgeS003G028082F04LogY
  have hBridge8 : (q11EdgeS003G028082F04LogY ^ 2) = N3.frac (87424991569385861223889) (3622726303940051103978961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F04LogH2 = N3.frac (4789662660728611869203906869413501291258820770544463460074800963245334666144) (23534868293542074853828720086797245674530162970256158917279891020775263252095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F04LogH3 = N3.frac (1324159153465834017870110936783492543465022571373135) (9095033090168586466969996565127099536532907133188053) := rfl
  have hInt19 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9095033090168586466969996565127099536532907133188053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4706973658708414970765744017359449134906032594051231783455978204155052650419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87424991569385861223889 : Int) * (1324159153465834017870110936783492543465022571373135 : Int) * (4706973658708414970765744017359449134906032594051231783455978204155052650419 : Int) = (16537800404039379687632570410810431270557635298646335323764551818056403145 : Int) * 3622726303940051103978961 * 9095033090168586466969996565127099536532907133188053 := rfl
  have hBridge23 : ((q11EdgeS003G028082F04LogY ^ 2) * q11EdgeS003G028082F04LogH3) = N3.frac (16537800404039379687632570410810431270557635298646335323764551818056403145) (4706973658708414970765744017359449134906032594051231783455978204155052650419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4706973658708414970765744017359449134906032594051231783455978204155052650419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23534868293542074853828720086797245674530162970256158917279891020775263252095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4706973658708414970765744017359449134906032594051231783455978204155052650419 + (16537800404039379687632570410810431270557635298646335323764551818056403145 : Int) * 5) * (23534868293542074853828720086797245674530162970256158917279891020775263252095 : Int) = (4789662660728611869203906869413501291258820770544463460074800963245334666144 : Int) * 5 * 4706973658708414970765744017359449134906032594051231783455978204155052650419 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082F04LogY ^ 2) * q11EdgeS003G028082F04LogH3)) = N3.frac (4789662660728611869203906869413501291258820770544463460074800963245334666144) (23534868293542074853828720086797245674530162970256158917279891020775263252095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23534868293542074853828720086797245674530162970256158917279891020775263252095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23534868293542074853828720086797245674530162970256158917279891020775263252095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4789662660728611869203906869413501291258820770544463460074800963245334666144 : Int) * 23534868293542074853828720086797245674530162970256158917279891020775263252095 = (4789662660728611869203906869413501291258820770544463460074800963245334666144 : Int) * 23534868293542074853828720086797245674530162970256158917279891020775263252095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082F04LogY ^ 2) * q11EdgeS003G028082F04LogH3)) = q11EdgeS003G028082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F04LogY ^ 2) 2 3 q11EdgeS003G028082F04LogH3 q11EdgeS003G028082F04LogH2 q11EdgeS003G028082F04LogH3_exact hBridge32
theorem q11EdgeS003G028082F04LogH1_exact : hsum (q11EdgeS003G028082F04LogY ^ 2) 1 5 = q11EdgeS003G028082F04LogH1 := by
  have hBridge1 : q11EdgeS003G028082F04LogY = N3.frac (-295677174583) (1903346080969) := rfl
  have hInt2 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-295677174583 : Int) * (-295677174583 : Int) * (3622726303940051103978961 : Int) = (87424991569385861223889 : Int) * 1903346080969 * 1903346080969 := rfl
  have hBridge6 : (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) = N3.frac (87424991569385861223889) (3622726303940051103978961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F04LogY ^ 2) = (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) := pow_two q11EdgeS003G028082F04LogY
  have hBridge8 : (q11EdgeS003G028082F04LogY ^ 2) = N3.frac (87424991569385861223889) (3622726303940051103978961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F04LogH1 = N3.frac (28838865026660927322326461727829107660763946199975854507683538445763757944030954511886731822825371781) (85260386426779578531503857958029320164724422737818770687120643668193252538732697883621444299319173295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F04LogH2 = N3.frac (4789662660728611869203906869413501291258820770544463460074800963245334666144) (23534868293542074853828720086797245674530162970256158917279891020775263252095) := rfl
  have hInt19 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23534868293542074853828720086797245674530162970256158917279891020775263252095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85260386426779578531503857958029320164724422737818770687120643668193252538732697883621444299319173295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87424991569385861223889 : Int) * (4789662660728611869203906869413501291258820770544463460074800963245334666144 : Int) * (85260386426779578531503857958029320164724422737818770687120643668193252538732697883621444299319173295 : Int) = (418736217734401145158509075152667605855805287369597611976657223032673764453388550679583723052314016 : Int) * 3622726303940051103978961 * 23534868293542074853828720086797245674530162970256158917279891020775263252095 := rfl
  have hBridge23 : ((q11EdgeS003G028082F04LogY ^ 2) * q11EdgeS003G028082F04LogH2) = N3.frac (418736217734401145158509075152667605855805287369597611976657223032673764453388550679583723052314016) (85260386426779578531503857958029320164724422737818770687120643668193252538732697883621444299319173295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85260386426779578531503857958029320164724422737818770687120643668193252538732697883621444299319173295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85260386426779578531503857958029320164724422737818770687120643668193252538732697883621444299319173295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85260386426779578531503857958029320164724422737818770687120643668193252538732697883621444299319173295 + (418736217734401145158509075152667605855805287369597611976657223032673764453388550679583723052314016 : Int) * 3) * (85260386426779578531503857958029320164724422737818770687120643668193252538732697883621444299319173295 : Int) = (28838865026660927322326461727829107660763946199975854507683538445763757944030954511886731822825371781 : Int) * 3 * 85260386426779578531503857958029320164724422737818770687120643668193252538732697883621444299319173295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082F04LogY ^ 2) * q11EdgeS003G028082F04LogH2)) = N3.frac (28838865026660927322326461727829107660763946199975854507683538445763757944030954511886731822825371781) (85260386426779578531503857958029320164724422737818770687120643668193252538732697883621444299319173295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85260386426779578531503857958029320164724422737818770687120643668193252538732697883621444299319173295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85260386426779578531503857958029320164724422737818770687120643668193252538732697883621444299319173295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28838865026660927322326461727829107660763946199975854507683538445763757944030954511886731822825371781 : Int) * 85260386426779578531503857958029320164724422737818770687120643668193252538732697883621444299319173295 = (28838865026660927322326461727829107660763946199975854507683538445763757944030954511886731822825371781 : Int) * 85260386426779578531503857958029320164724422737818770687120643668193252538732697883621444299319173295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082F04LogY ^ 2) * q11EdgeS003G028082F04LogH2)) = q11EdgeS003G028082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F04LogY ^ 2) 1 4 q11EdgeS003G028082F04LogH2 q11EdgeS003G028082F04LogH1 q11EdgeS003G028082F04LogH2_exact hBridge32
theorem q11EdgeS003G028082F04LogH0_exact : hsum (q11EdgeS003G028082F04LogY ^ 2) 0 6 = q11EdgeS003G028082F04LogH0 := by
  have hBridge1 : q11EdgeS003G028082F04LogY = N3.frac (-295677174583) (1903346080969) := rfl
  have hInt2 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-295677174583 : Int) * (-295677174583 : Int) * (3622726303940051103978961 : Int) = (87424991569385861223889 : Int) * 1903346080969 * 1903346080969 := rfl
  have hBridge6 : (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) = N3.frac (87424991569385861223889) (3622726303940051103978961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F04LogY ^ 2) = (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) := pow_two q11EdgeS003G028082F04LogY
  have hBridge8 : (q11EdgeS003G028082F04LogY ^ 2) = N3.frac (87424991569385861223889) (3622726303940051103978961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082F04LogH0 = N3.frac (311396282124214171446630974789743242584967989782152089789304191985727298273899459981963560494590908719540573358969029696722804) (308875044592387683115500105063690573106935797416427009998860939957423731004177816421399196724227379088887662122718691593046495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082F04LogH1 = N3.frac (28838865026660927322326461727829107660763946199975854507683538445763757944030954511886731822825371781) (85260386426779578531503857958029320164724422737818770687120643668193252538732697883621444299319173295) := rfl
  have hInt19 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85260386426779578531503857958029320164724422737818770687120643668193252538732697883621444299319173295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (308875044592387683115500105063690573106935797416427009998860939957423731004177816421399196724227379088887662122718691593046495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87424991569385861223889 : Int) * (28838865026660927322326461727829107660763946199975854507683538445763757944030954511886731822825371781 : Int) * (308875044592387683115500105063690573106935797416427009998860939957423731004177816421399196724227379088887662122718691593046495 : Int) = (2521237531826488331130869726052669478032192365725079790443252028303567269721643560564363770363529630652911236250338103676309 : Int) * 3622726303940051103978961 * 85260386426779578531503857958029320164724422737818770687120643668193252538732697883621444299319173295 := rfl
  have hBridge23 : ((q11EdgeS003G028082F04LogY ^ 2) * q11EdgeS003G028082F04LogH1) = N3.frac (2521237531826488331130869726052669478032192365725079790443252028303567269721643560564363770363529630652911236250338103676309) (308875044592387683115500105063690573106935797416427009998860939957423731004177816421399196724227379088887662122718691593046495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (308875044592387683115500105063690573106935797416427009998860939957423731004177816421399196724227379088887662122718691593046495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (308875044592387683115500105063690573106935797416427009998860939957423731004177816421399196724227379088887662122718691593046495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 308875044592387683115500105063690573106935797416427009998860939957423731004177816421399196724227379088887662122718691593046495 + (2521237531826488331130869726052669478032192365725079790443252028303567269721643560564363770363529630652911236250338103676309 : Int) * 1) * (308875044592387683115500105063690573106935797416427009998860939957423731004177816421399196724227379088887662122718691593046495 : Int) = (311396282124214171446630974789743242584967989782152089789304191985727298273899459981963560494590908719540573358969029696722804 : Int) * 1 * 308875044592387683115500105063690573106935797416427009998860939957423731004177816421399196724227379088887662122718691593046495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082F04LogY ^ 2) * q11EdgeS003G028082F04LogH1)) = N3.frac (311396282124214171446630974789743242584967989782152089789304191985727298273899459981963560494590908719540573358969029696722804) (308875044592387683115500105063690573106935797416427009998860939957423731004177816421399196724227379088887662122718691593046495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (308875044592387683115500105063690573106935797416427009998860939957423731004177816421399196724227379088887662122718691593046495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (308875044592387683115500105063690573106935797416427009998860939957423731004177816421399196724227379088887662122718691593046495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (311396282124214171446630974789743242584967989782152089789304191985727298273899459981963560494590908719540573358969029696722804 : Int) * 308875044592387683115500105063690573106935797416427009998860939957423731004177816421399196724227379088887662122718691593046495 = (311396282124214171446630974789743242584967989782152089789304191985727298273899459981963560494590908719540573358969029696722804 : Int) * 308875044592387683115500105063690573106935797416427009998860939957423731004177816421399196724227379088887662122718691593046495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082F04LogY ^ 2) * q11EdgeS003G028082F04LogH1)) = q11EdgeS003G028082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082F04LogY ^ 2) 0 5 q11EdgeS003G028082F04LogH1 q11EdgeS003G028082F04LogH0 q11EdgeS003G028082F04LogH1_exact hBridge32
theorem q11EdgeS003G028082F04LogP0_exact : (q11EdgeS003G028082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G028082F04LogP0 := by
  have hBridge1 : q11EdgeS003G028082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G028082F04LogP1_exact : (q11EdgeS003G028082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G028082F04LogP1 := by
  have hBridge1 : q11EdgeS003G028082F04LogP1 = N3.frac (87424991569385861223889) (3622726303940051103978961) := rfl
  have hBridge2 : q11EdgeS003G028082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082F04LogY = N3.frac (-295677174583) (1903346080969) := rfl
  have hInt4 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-295677174583 : Int) * (-295677174583 : Int) * (3622726303940051103978961 : Int) = (87424991569385861223889 : Int) * 1903346080969 * 1903346080969 := rfl
  have hBridge8 : (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) = N3.frac (87424991569385861223889) (3622726303940051103978961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F04LogY ^ 2) = (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) := pow_two q11EdgeS003G028082F04LogY
  have hBridge10 : (q11EdgeS003G028082F04LogY ^ 2) = N3.frac (87424991569385861223889) (3622726303940051103978961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (87424991569385861223889 : Int) * (3622726303940051103978961 : Int) = (87424991569385861223889 : Int) * 1 * 3622726303940051103978961 := rfl
  have hBridge15 : (q11EdgeS003G028082F04LogP0 * (q11EdgeS003G028082F04LogY ^ 2)) = N3.frac (87424991569385861223889) (3622726303940051103978961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87424991569385861223889 : Int) * 3622726303940051103978961 = (87424991569385861223889 : Int) * 3622726303940051103978961 := rfl
  have hBridge19 : (q11EdgeS003G028082F04LogP0 * (q11EdgeS003G028082F04LogY ^ 2)) = q11EdgeS003G028082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F04LogY ^ 2) 0 q11EdgeS003G028082F04LogP0 q11EdgeS003G028082F04LogP1 q11EdgeS003G028082F04LogP0_exact hBridge19
theorem q11EdgeS003G028082F04LogP2_exact : (q11EdgeS003G028082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G028082F04LogP2 := by
  have hBridge1 : q11EdgeS003G028082F04LogP2 = N3.frac (7643129150907188910251748581667783116984284321) (13124145873259143530981236024714429345646330639521) := rfl
  have hBridge2 : q11EdgeS003G028082F04LogP1 = N3.frac (87424991569385861223889) (3622726303940051103978961) := rfl
  have hBridge3 : q11EdgeS003G028082F04LogY = N3.frac (-295677174583) (1903346080969) := rfl
  have hInt4 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-295677174583 : Int) * (-295677174583 : Int) * (3622726303940051103978961 : Int) = (87424991569385861223889 : Int) * 1903346080969 * 1903346080969 := rfl
  have hBridge8 : (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) = N3.frac (87424991569385861223889) (3622726303940051103978961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F04LogY ^ 2) = (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) := pow_two q11EdgeS003G028082F04LogY
  have hBridge10 : (q11EdgeS003G028082F04LogY ^ 2) = N3.frac (87424991569385861223889) (3622726303940051103978961) := hBridge9.trans hBridge8
  have hInt11 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13124145873259143530981236024714429345646330639521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87424991569385861223889 : Int) * (87424991569385861223889 : Int) * (13124145873259143530981236024714429345646330639521 : Int) = (7643129150907188910251748581667783116984284321 : Int) * 3622726303940051103978961 * 3622726303940051103978961 := rfl
  have hBridge15 : (q11EdgeS003G028082F04LogP1 * (q11EdgeS003G028082F04LogY ^ 2)) = N3.frac (7643129150907188910251748581667783116984284321) (13124145873259143530981236024714429345646330639521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13124145873259143530981236024714429345646330639521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13124145873259143530981236024714429345646330639521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7643129150907188910251748581667783116984284321 : Int) * 13124145873259143530981236024714429345646330639521 = (7643129150907188910251748581667783116984284321 : Int) * 13124145873259143530981236024714429345646330639521 := rfl
  have hBridge19 : (q11EdgeS003G028082F04LogP1 * (q11EdgeS003G028082F04LogY ^ 2)) = q11EdgeS003G028082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F04LogY ^ 2) 1 q11EdgeS003G028082F04LogP1 q11EdgeS003G028082F04LogP2 q11EdgeS003G028082F04LogP1_exact hBridge19
theorem q11EdgeS003G028082F04LogP3_exact : (q11EdgeS003G028082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G028082F04LogP3 := by
  have hBridge1 : q11EdgeS003G028082F04LogP3 = N3.frac (668200501581788306348760158707371914848096248131244856859879813344369) (47545188471802171421876202195549991261677096909608401853090688930859117681) := rfl
  have hBridge2 : q11EdgeS003G028082F04LogP2 = N3.frac (7643129150907188910251748581667783116984284321) (13124145873259143530981236024714429345646330639521) := rfl
  have hBridge3 : q11EdgeS003G028082F04LogY = N3.frac (-295677174583) (1903346080969) := rfl
  have hInt4 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-295677174583 : Int) * (-295677174583 : Int) * (3622726303940051103978961 : Int) = (87424991569385861223889 : Int) * 1903346080969 * 1903346080969 := rfl
  have hBridge8 : (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) = N3.frac (87424991569385861223889) (3622726303940051103978961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F04LogY ^ 2) = (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) := pow_two q11EdgeS003G028082F04LogY
  have hBridge10 : (q11EdgeS003G028082F04LogY ^ 2) = N3.frac (87424991569385861223889) (3622726303940051103978961) := hBridge9.trans hBridge8
  have hInt11 : (13124145873259143530981236024714429345646330639521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (47545188471802171421876202195549991261677096909608401853090688930859117681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7643129150907188910251748581667783116984284321 : Int) * (87424991569385861223889 : Int) * (47545188471802171421876202195549991261677096909608401853090688930859117681 : Int) = (668200501581788306348760158707371914848096248131244856859879813344369 : Int) * 13124145873259143530981236024714429345646330639521 * 3622726303940051103978961 := rfl
  have hBridge15 : (q11EdgeS003G028082F04LogP2 * (q11EdgeS003G028082F04LogY ^ 2)) = N3.frac (668200501581788306348760158707371914848096248131244856859879813344369) (47545188471802171421876202195549991261677096909608401853090688930859117681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47545188471802171421876202195549991261677096909608401853090688930859117681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (47545188471802171421876202195549991261677096909608401853090688930859117681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (668200501581788306348760158707371914848096248131244856859879813344369 : Int) * 47545188471802171421876202195549991261677096909608401853090688930859117681 = (668200501581788306348760158707371914848096248131244856859879813344369 : Int) * 47545188471802171421876202195549991261677096909608401853090688930859117681 := rfl
  have hBridge19 : (q11EdgeS003G028082F04LogP2 * (q11EdgeS003G028082F04LogY ^ 2)) = q11EdgeS003G028082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F04LogY ^ 2) 2 q11EdgeS003G028082F04LogP2 q11EdgeS003G028082F04LogP3 q11EdgeS003G028082F04LogP2_exact hBridge19
theorem q11EdgeS003G028082F04LogP4_exact : (q11EdgeS003G028082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G028082F04LogP4 := by
  have hBridge1 : q11EdgeS003G028082F04LogP4 = N3.frac (58417423217447246509826738564916132657458748815844605526275195665553843360783464096566431041) (172243204902585007134351228198039030635806914621856102398223522562006570785318581583073624847109441) := rfl
  have hBridge2 : q11EdgeS003G028082F04LogP3 = N3.frac (668200501581788306348760158707371914848096248131244856859879813344369) (47545188471802171421876202195549991261677096909608401853090688930859117681) := rfl
  have hBridge3 : q11EdgeS003G028082F04LogY = N3.frac (-295677174583) (1903346080969) := rfl
  have hInt4 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-295677174583 : Int) * (-295677174583 : Int) * (3622726303940051103978961 : Int) = (87424991569385861223889 : Int) * 1903346080969 * 1903346080969 := rfl
  have hBridge8 : (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) = N3.frac (87424991569385861223889) (3622726303940051103978961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F04LogY ^ 2) = (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) := pow_two q11EdgeS003G028082F04LogY
  have hBridge10 : (q11EdgeS003G028082F04LogY ^ 2) = N3.frac (87424991569385861223889) (3622726303940051103978961) := hBridge9.trans hBridge8
  have hInt11 : (47545188471802171421876202195549991261677096909608401853090688930859117681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (172243204902585007134351228198039030635806914621856102398223522562006570785318581583073624847109441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (668200501581788306348760158707371914848096248131244856859879813344369 : Int) * (87424991569385861223889 : Int) * (172243204902585007134351228198039030635806914621856102398223522562006570785318581583073624847109441 : Int) = (58417423217447246509826738564916132657458748815844605526275195665553843360783464096566431041 : Int) * 47545188471802171421876202195549991261677096909608401853090688930859117681 * 3622726303940051103978961 := rfl
  have hBridge15 : (q11EdgeS003G028082F04LogP3 * (q11EdgeS003G028082F04LogY ^ 2)) = N3.frac (58417423217447246509826738564916132657458748815844605526275195665553843360783464096566431041) (172243204902585007134351228198039030635806914621856102398223522562006570785318581583073624847109441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (172243204902585007134351228198039030635806914621856102398223522562006570785318581583073624847109441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (172243204902585007134351228198039030635806914621856102398223522562006570785318581583073624847109441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58417423217447246509826738564916132657458748815844605526275195665553843360783464096566431041 : Int) * 172243204902585007134351228198039030635806914621856102398223522562006570785318581583073624847109441 = (58417423217447246509826738564916132657458748815844605526275195665553843360783464096566431041 : Int) * 172243204902585007134351228198039030635806914621856102398223522562006570785318581583073624847109441 := rfl
  have hBridge19 : (q11EdgeS003G028082F04LogP3 * (q11EdgeS003G028082F04LogY ^ 2)) = q11EdgeS003G028082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F04LogY ^ 2) 3 q11EdgeS003G028082F04LogP3 q11EdgeS003G028082F04LogP4 q11EdgeS003G028082F04LogP3_exact hBridge19
theorem q11EdgeS003G028082F04LogP5_exact : (q11EdgeS003G028082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G028082F04LogP5 := by
  have hBridge1 : q11EdgeS003G028082F04LogP5 = N3.frac (5107142732290571398242993173405134885778412454614351086571352217998477059478974527795154140050059106093072980338449) (623989989075530672960606272855940551731183429124094969694668565570552991927631952366463023685307836543207398227714528470801) := rfl
  have hBridge2 : q11EdgeS003G028082F04LogP4 = N3.frac (58417423217447246509826738564916132657458748815844605526275195665553843360783464096566431041) (172243204902585007134351228198039030635806914621856102398223522562006570785318581583073624847109441) := rfl
  have hBridge3 : q11EdgeS003G028082F04LogY = N3.frac (-295677174583) (1903346080969) := rfl
  have hInt4 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-295677174583 : Int) * (-295677174583 : Int) * (3622726303940051103978961 : Int) = (87424991569385861223889 : Int) * 1903346080969 * 1903346080969 := rfl
  have hBridge8 : (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) = N3.frac (87424991569385861223889) (3622726303940051103978961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F04LogY ^ 2) = (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) := pow_two q11EdgeS003G028082F04LogY
  have hBridge10 : (q11EdgeS003G028082F04LogY ^ 2) = N3.frac (87424991569385861223889) (3622726303940051103978961) := hBridge9.trans hBridge8
  have hInt11 : (172243204902585007134351228198039030635806914621856102398223522562006570785318581583073624847109441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (623989989075530672960606272855940551731183429124094969694668565570552991927631952366463023685307836543207398227714528470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58417423217447246509826738564916132657458748815844605526275195665553843360783464096566431041 : Int) * (87424991569385861223889 : Int) * (623989989075530672960606272855940551731183429124094969694668565570552991927631952366463023685307836543207398227714528470801 : Int) = (5107142732290571398242993173405134885778412454614351086571352217998477059478974527795154140050059106093072980338449 : Int) * 172243204902585007134351228198039030635806914621856102398223522562006570785318581583073624847109441 * 3622726303940051103978961 := rfl
  have hBridge15 : (q11EdgeS003G028082F04LogP4 * (q11EdgeS003G028082F04LogY ^ 2)) = N3.frac (5107142732290571398242993173405134885778412454614351086571352217998477059478974527795154140050059106093072980338449) (623989989075530672960606272855940551731183429124094969694668565570552991927631952366463023685307836543207398227714528470801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (623989989075530672960606272855940551731183429124094969694668565570552991927631952366463023685307836543207398227714528470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (623989989075530672960606272855940551731183429124094969694668565570552991927631952366463023685307836543207398227714528470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5107142732290571398242993173405134885778412454614351086571352217998477059478974527795154140050059106093072980338449 : Int) * 623989989075530672960606272855940551731183429124094969694668565570552991927631952366463023685307836543207398227714528470801 = (5107142732290571398242993173405134885778412454614351086571352217998477059478974527795154140050059106093072980338449 : Int) * 623989989075530672960606272855940551731183429124094969694668565570552991927631952366463023685307836543207398227714528470801 := rfl
  have hBridge19 : (q11EdgeS003G028082F04LogP4 * (q11EdgeS003G028082F04LogY ^ 2)) = q11EdgeS003G028082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F04LogY ^ 2) 4 q11EdgeS003G028082F04LogP4 q11EdgeS003G028082F04LogP5 q11EdgeS003G028082F04LogP4_exact hBridge19
theorem q11EdgeS003G028082F04LogP6_exact : (q11EdgeS003G028082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G028082F04LogP6 := by
  have hBridge1 : q11EdgeS003G028082F04LogP6 = N3.frac (446491910314153476894843670958369651780594264199527827340099390951214265939351846717365753812889556613301702953794469028874871764584008161) (2260544946819190100719951650624331552040024347244247058289602552456700420022867544342263331512280223441815802310715472698311295613206025849806817761) := rfl
  have hBridge2 : q11EdgeS003G028082F04LogP5 = N3.frac (5107142732290571398242993173405134885778412454614351086571352217998477059478974527795154140050059106093072980338449) (623989989075530672960606272855940551731183429124094969694668565570552991927631952366463023685307836543207398227714528470801) := rfl
  have hBridge3 : q11EdgeS003G028082F04LogY = N3.frac (-295677174583) (1903346080969) := rfl
  have hInt4 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-295677174583 : Int) * (-295677174583 : Int) * (3622726303940051103978961 : Int) = (87424991569385861223889 : Int) * 1903346080969 * 1903346080969 := rfl
  have hBridge8 : (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) = N3.frac (87424991569385861223889) (3622726303940051103978961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F04LogY ^ 2) = (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) := pow_two q11EdgeS003G028082F04LogY
  have hBridge10 : (q11EdgeS003G028082F04LogY ^ 2) = N3.frac (87424991569385861223889) (3622726303940051103978961) := hBridge9.trans hBridge8
  have hInt11 : (623989989075530672960606272855940551731183429124094969694668565570552991927631952366463023685307836543207398227714528470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2260544946819190100719951650624331552040024347244247058289602552456700420022867544342263331512280223441815802310715472698311295613206025849806817761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5107142732290571398242993173405134885778412454614351086571352217998477059478974527795154140050059106093072980338449 : Int) * (87424991569385861223889 : Int) * (2260544946819190100719951650624331552040024347244247058289602552456700420022867544342263331512280223441815802310715472698311295613206025849806817761 : Int) = (446491910314153476894843670958369651780594264199527827340099390951214265939351846717365753812889556613301702953794469028874871764584008161 : Int) * 623989989075530672960606272855940551731183429124094969694668565570552991927631952366463023685307836543207398227714528470801 * 3622726303940051103978961 := rfl
  have hBridge15 : (q11EdgeS003G028082F04LogP5 * (q11EdgeS003G028082F04LogY ^ 2)) = N3.frac (446491910314153476894843670958369651780594264199527827340099390951214265939351846717365753812889556613301702953794469028874871764584008161) (2260544946819190100719951650624331552040024347244247058289602552456700420022867544342263331512280223441815802310715472698311295613206025849806817761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2260544946819190100719951650624331552040024347244247058289602552456700420022867544342263331512280223441815802310715472698311295613206025849806817761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2260544946819190100719951650624331552040024347244247058289602552456700420022867544342263331512280223441815802310715472698311295613206025849806817761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (446491910314153476894843670958369651780594264199527827340099390951214265939351846717365753812889556613301702953794469028874871764584008161 : Int) * 2260544946819190100719951650624331552040024347244247058289602552456700420022867544342263331512280223441815802310715472698311295613206025849806817761 = (446491910314153476894843670958369651780594264199527827340099390951214265939351846717365753812889556613301702953794469028874871764584008161 : Int) * 2260544946819190100719951650624331552040024347244247058289602552456700420022867544342263331512280223441815802310715472698311295613206025849806817761 := rfl
  have hBridge19 : (q11EdgeS003G028082F04LogP5 * (q11EdgeS003G028082F04LogY ^ 2)) = q11EdgeS003G028082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F04LogY ^ 2) 5 q11EdgeS003G028082F04LogP5 q11EdgeS003G028082F04LogP6 q11EdgeS003G028082F04LogP5_exact hBridge19
def q11EdgeS003G028082F04LogPositive : QI := ⟨((4228342434917 : Rat) / 1099511627776), ((2114171217529 : Rat) / 549755813888)⟩
theorem q11EdgeS003G028082F04LogPositive_exact : logPos q11EdgeS003G028082F04LogArgument q11EdgeS003G028082F04LogK = q11EdgeS003G028082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G028082F04LogArgument q11EdgeS003G028082F04LogK q11EdgeS003G028082F04LogDown q11EdgeS003G028082F04LogUp q11EdgeS003G028082F04LogY q11EdgeS003G028082F04LogH0 q11EdgeS003G028082F04LogP6 q11EdgeS003G028082F04LogPositive
    q11EdgeS003G028082F04LogDown_exact q11EdgeS003G028082F04LogUp_exact q11EdgeS003G028082F04LogY_exact q11EdgeS003G028082F04LogH0_exact q11EdgeS003G028082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F04LogDown = N3.frac (803834453193) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G028082F04LogUp = N3.frac (401917226597) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G028082F04LogY = N3.frac (-295677174583) (1903346080969) := rfl
  have hBridge7 : q11EdgeS003G028082F04LogH0 = N3.frac (311396282124214171446630974789743242584967989782152089789304191985727298273899459981963560494590908719540573358969029696722804) (308875044592387683115500105063690573106935797416427009998860939957423731004177816421399196724227379088887662122718691593046495) := rfl
  have hBridge8 : q11EdgeS003G028082F04LogP6 = N3.frac (446491910314153476894843670958369651780594264199527827340099390951214265939351846717365753812889556613301702953794469028874871764584008161) (2260544946819190100719951650624331552040024347244247058289602552456700420022867544342263331512280223441815802310715472698311295613206025849806817761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (803834453193 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 803834453192 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G028082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1903346080969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1903346080968 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-295677174583 : Int) * 1 < (0 : Int) * 1903346080969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295677174582 rfl
  have hBridge16 : q11EdgeS003G028082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G028082F04LogY) = N3.frac (295677174583) (1903346080969) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-295677174583) (1903346080969))
  have hInt18 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (308875044592387683115500105063690573106935797416427009998860939957423731004177816421399196724227379088887662122718691593046495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (587896105634046212708192977151483204462755836164851264783970547221974076124519905851678093312542844643284633598773245183268413669651653655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-295677174583 : Int) * (311396282124214171446630974789743242584967989782152089789304191985727298273899459981963560494590908719540573358969029696722804 : Int) * (587896105634046212708192977151483204462755836164851264783970547221974076124519905851678093312542844643284633598773245183268413669651653655 : Int) = (-92072772874138395662508200400082384455540100526283943590090387259857639815960685181276461707503437944632215092611804522528020061265290732 : Int) * 1903346080969 * 308875044592387683115500105063690573106935797416427009998860939957423731004177816421399196724227379088887662122718691593046495 := rfl
  have hBridge22 : (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogH0) = N3.frac (-92072772874138395662508200400082384455540100526283943590090387259857639815960685181276461707503437944632215092611804522528020061265290732) (587896105634046212708192977151483204462755836164851264783970547221974076124519905851678093312542844643284633598773245183268413669651653655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (587896105634046212708192977151483204462755836164851264783970547221974076124519905851678093312542844643284633598773245183268413669651653655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (587896105634046212708192977151483204462755836164851264783970547221974076124519905851678093312542844643284633598773245183268413669651653655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-92072772874138395662508200400082384455540100526283943590090387259857639815960685181276461707503437944632215092611804522528020061265290732 : Int) * (587896105634046212708192977151483204462755836164851264783970547221974076124519905851678093312542844643284633598773245183268413669651653655 : Int) = (-184145545748276791325016400800164768911080201052567887180180774519715279631921370362552923415006875889264430185223609045056040122530581464 : Int) * 1 * 587896105634046212708192977151483204462755836164851264783970547221974076124519905851678093312542844643284633598773245183268413669651653655 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogH0)) = N3.frac (-184145545748276791325016400800164768911080201052567887180180774519715279631921370362552923415006875889264430185223609045056040122530581464) (587896105634046212708192977151483204462755836164851264783970547221974076124519905851678093312542844643284633598773245183268413669651653655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2260544946819190100719951650624331552040024347244247058289602552456700420022867544342263331512280223441815802310715472698311295613206025849806817761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4302599365382582000447920359602984161650673618358680033426721922459079987515421157885231740829292203384903751925274749394761120169780530982805114391136533290409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (295677174583 : Int) * (446491910314153476894843670958369651780594264199527827340099390951214265939351846717365753812889556613301702953794469028874871764584008161 : Int) * (4302599365382582000447920359602984161650673618358680033426721922459079987515421157885231740829292203384903751925274749394761120169780530982805114391136533290409 : Int) = (132017466515855135963693148830450470454579687067212216150605248134854150945989926471714009447999143346448669844320294001350421926798643057389893771863 : Int) * 1903346080969 * 2260544946819190100719951650624331552040024347244247058289602552456700420022867544342263331512280223441815802310715472698311295613206025849806817761 := rfl
  have hBridge32 : ((-q11EdgeS003G028082F04LogY) * q11EdgeS003G028082F04LogP6) = N3.frac (132017466515855135963693148830450470454579687067212216150605248134854150945989926471714009447999143346448669844320294001350421926798643057389893771863) (4302599365382582000447920359602984161650673618358680033426721922459079987515421157885231740829292203384903751925274749394761120169780530982805114391136533290409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1903346080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-295677174583 : Int) * (-295677174583 : Int) * (3622726303940051103978961 : Int) = (87424991569385861223889 : Int) * 1903346080969 * 1903346080969 := rfl
  have hBridge37 : (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) = N3.frac (87424991569385861223889) (3622726303940051103978961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G028082F04LogY ^ 2) = (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogY) := pow_two q11EdgeS003G028082F04LogY
  have hBridge39 : (q11EdgeS003G028082F04LogY ^ 2) = N3.frac (87424991569385861223889) (3622726303940051103978961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3622726303940051103978961 - (87424991569385861223889 : Int) * 1) * (3622726303940051103978961 : Int) = (3535301312370665242755072 : Int) * 1 * 3622726303940051103978961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G028082F04LogY ^ 2)) = N3.frac (3535301312370665242755072) (3622726303940051103978961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4302599365382582000447920359602984161650673618358680033426721922459079987515421157885231740829292203384903751925274749394761120169780530982805114391136533290409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3622726303940051103978961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4198767421789185495687900800846062550835758874775966308756948268369749497702769204452456653198614375027569481959479168616507745422530623111776729826468632199168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3535301312370665242755072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (132017466515855135963693148830450470454579687067212216150605248134854150945989926471714009447999143346448669844320294001350421926798643057389893771863 : Int) * 3622726303940051103978961 * (4198767421789185495687900800846062550835758874775966308756948268369749497702769204452456653198614375027569481959479168616507745422530623111776729826468632199168 : Int) = (132017466515855135963693148830450470454579687067212216150605248134854150945989926471714009447999143346448669844320294001350421926798643057389893771863 : Int) * 4302599365382582000447920359602984161650673618358680033426721922459079987515421157885231740829292203384903751925274749394761120169780530982805114391136533290409 * (3535301312370665242755072 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G028082F04LogY) * q11EdgeS003G028082F04LogP6) / ((1 : Rat) - (q11EdgeS003G028082F04LogY ^ 2))) = N3.frac (132017466515855135963693148830450470454579687067212216150605248134854150945989926471714009447999143346448669844320294001350421926798643057389893771863) (4198767421789185495687900800846062550835758874775966308756948268369749497702769204452456653198614375027569481959479168616507745422530623111776729826468632199168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4198767421789185495687900800846062550835758874775966308756948268369749497702769204452456653198614375027569481959479168616507745422530623111776729826468632199168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2099383710894592747843950400423031275417879437387983154378474134184874748851384602226228326599307187513784740979739584308253872711265311555888364913234316099584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (132017466515855135963693148830450470454579687067212216150605248134854150945989926471714009447999143346448669844320294001350421926798643057389893771863 : Int) * (2099383710894592747843950400423031275417879437387983154378474134184874748851384602226228326599307187513784740979739584308253872711265311555888364913234316099584 : Int) = (132017466515855135963693148830450470454579687067212216150605248134854150945989926471714009447999143346448669844320294001350421926798643057389893771863 : Int) * 1 * 4198767421789185495687900800846062550835758874775966308756948268369749497702769204452456653198614375027569481959479168616507745422530623111776729826468632199168 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G028082F04LogY) * q11EdgeS003G028082F04LogP6) / ((1 : Rat) - (q11EdgeS003G028082F04LogY ^ 2)))) = N3.frac (132017466515855135963693148830450470454579687067212216150605248134854150945989926471714009447999143346448669844320294001350421926798643057389893771863) (2099383710894592747843950400423031275417879437387983154378474134184874748851384602226228326599307187513784740979739584308253872711265311555888364913234316099584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G028082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G028082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G028082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G028082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((401917226597 : Int) * 1099511627776 - (803834453193 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G028082F04LogUp - q11EdgeS003G028082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (803834453193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (803834453193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (803834453193 : Int) = (1 : Int) * 1099511627776 * (803834453193 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G028082F04LogUp - q11EdgeS003G028082F04LogDown) / q11EdgeS003G028082F04LogDown) = N3.frac (1) (803834453193) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (587896105634046212708192977151483204462755836164851264783970547221974076124519905851678093312542844643284633598773245183268413669651653655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2099383710894592747843950400423031275417879437387983154378474134184874748851384602226228326599307187513784740979739584308253872711265311555888364913234316099584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (346398312297607803394251816069800160443950107169017220472448232140504333560478459367327673888885685939774482261657031410861888997358776406721580210683662156431360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-184145545748276791325016400800164768911080201052567887180180774519715279631921370362552923415006875889264430185223609045056040122530581464 : Int) * 2099383710894592747843950400423031275417879437387983154378474134184874748851384602226228326599307187513784740979739584308253872711265311555888364913234316099584 - (132017466515855135963693148830450470454579687067212216150605248134854150945989926471714009447999143346448669844320294001350421926798643057389893771863 : Int) * 587896105634046212708192977151483204462755836164851264783970547221974076124519905851678093312542844643284633598773245183268413669651653655) * (346398312297607803394251816069800160443950107169017220472448232140504333560478459367327673888885685939774482261657031410861888997358776406721580210683662156431360 : Int) = (-108501664946965434563037919705518355487598243893613759051581174456343289617115877139019259053024606371946901622285308037382577086610028343630133225494946721554963 : Int) * 587896105634046212708192977151483204462755836164851264783970547221974076124519905851678093312542844643284633598773245183268413669651653655 * 2099383710894592747843950400423031275417879437387983154378474134184874748851384602226228326599307187513784740979739584308253872711265311555888364913234316099584 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082F04LogY) * q11EdgeS003G028082F04LogP6) / ((1 : Rat) - (q11EdgeS003G028082F04LogY ^ 2))))) = N3.frac (-108501664946965434563037919705518355487598243893613759051581174456343289617115877139019259053024606371946901622285308037382577086610028343630133225494946721554963) (346398312297607803394251816069800160443950107169017220472448232140504333560478459367327673888885685939774482261657031410861888997358776406721580210683662156431360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G028082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (346398312297607803394251816069800160443950107169017220472448232140504333560478459367327673888885685939774482261657031410861888997358776406721580210683662156431360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (33035117368469982470917874915103927654643068997289392516369651044893678051040502487881438626183098405816505647817328587614239597068669930145414372509351936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-108501664946965434563037919705518355487598243893613759051581174456343289617115877139019259053024606371946901622285308037382577086610028343630133225494946721554963 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 346398312297607803394251816069800160443950107169017220472448232140504333560478459367327673888885685939774482261657031410861888997358776406721580210683662156431360) * (33035117368469982470917874915103927654643068997289392516369651044893678051040502487881438626183098405816505647817328587614239597068669930145414372509351936000000000000000000000 : Int) = (127041665665807365838560687386464485806898277991357992216749890229052577925759334933465598867152253287697686597520456890440617345073322532602544087268216998206941301071806715997 : Int) * 346398312297607803394251816069800160443950107169017220472448232140504333560478459367327673888885685939774482261657031410861888997358776406721580210683662156431360 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082F04LogY) * q11EdgeS003G028082F04LogP6) / ((1 : Rat) - (q11EdgeS003G028082F04LogY ^ 2))))) + ((q11EdgeS003G028082F04LogK : Rat) * L2.lo)) = N3.frac (127041665665807365838560687386464485806898277991357992216749890229052577925759334933465598867152253287697686597520456890440617345073322532602544087268216998206941301071806715997) (33035117368469982470917874915103927654643068997289392516369651044893678051040502487881438626183098405816505647817328587614239597068669930145414372509351936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (587896105634046212708192977151483204462755836164851264783970547221974076124519905851678093312542844643284633598773245183268413669651653655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2099383710894592747843950400423031275417879437387983154378474134184874748851384602226228326599307187513784740979739584308253872711265311555888364913234316099584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (346398312297607803394251816069800160443950107169017220472448232140504333560478459367327673888885685939774482261657031410861888997358776406721580210683662156431360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-184145545748276791325016400800164768911080201052567887180180774519715279631921370362552923415006875889264430185223609045056040122530581464 : Int) * 2099383710894592747843950400423031275417879437387983154378474134184874748851384602226228326599307187513784740979739584308253872711265311555888364913234316099584 + (132017466515855135963693148830450470454579687067212216150605248134854150945989926471714009447999143346448669844320294001350421926798643057389893771863 : Int) * 587896105634046212708192977151483204462755836164851264783970547221974076124519905851678093312542844643284633598773245183268413669651653655) * (346398312297607803394251816069800160443950107169017220472448232140504333560478459367327673888885685939774482261657031410861888997358776406721580210683662156431360 : Int) = (-108501664903399670612805724837499616373549588643602462319401143126643557732614007326842583317358983254107184317957246988756880066164389107786581016556281776840173 : Int) * 587896105634046212708192977151483204462755836164851264783970547221974076124519905851678093312542844643284633598773245183268413669651653655 * 2099383710894592747843950400423031275417879437387983154378474134184874748851384602226228326599307187513784740979739584308253872711265311555888364913234316099584 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082F04LogY) * q11EdgeS003G028082F04LogP6) / ((1 : Rat) - (q11EdgeS003G028082F04LogY ^ 2))))) = N3.frac (-108501664903399670612805724837499616373549588643602462319401143126643557732614007326842583317358983254107184317957246988756880066164389107786581016556281776840173) (346398312297607803394251816069800160443950107169017220472448232140504333560478459367327673888885685939774482261657031410861888997358776406721580210683662156431360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (346398312297607803394251816069800160443950107169017220472448232140504333560478459367327673888885685939774482261657031410861888997358776406721580210683662156431360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (803834453193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (346398312297607803394251816069800160443950107169017220472448232140504333560478459367327673888885685939774482261657031410861888997358776406721580210683662156431360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-108501664903399670612805724837499616373549588643602462319401143126643557732614007326842583317358983254107184317957246988756880066164389107786581016556281776840173 : Int) * 803834453193 + (1 : Int) * 346398312297607803394251816069800160443950107169017220472448232140504333560478459367327673888885685939774482261657031410861888997358776406721580210683662156431360) * (346398312297607803394251816069800160443950107169017220472448232140504333560478459367327673888885685939774482261657031410861888997358776406721580210683662156431360 : Int) = (-108501664902968738210093150573566287575150016061021416121408836737830520505035024532685420237792654688774361649269594075719896791705606837817351670395548956892653 : Int) * 346398312297607803394251816069800160443950107169017220472448232140504333560478459367327673888885685939774482261657031410861888997358776406721580210683662156431360 * 803834453193 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082F04LogY) * q11EdgeS003G028082F04LogP6) / ((1 : Rat) - (q11EdgeS003G028082F04LogY ^ 2))))) + ((q11EdgeS003G028082F04LogUp - q11EdgeS003G028082F04LogDown) / q11EdgeS003G028082F04LogDown)) = N3.frac (-108501664902968738210093150573566287575150016061021416121408836737830520505035024532685420237792654688774361649269594075719896791705606837817351670395548956892653) (346398312297607803394251816069800160443950107169017220472448232140504333560478459367327673888885685939774482261657031410861888997358776406721580210683662156431360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G028082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (346398312297607803394251816069800160443950107169017220472448232140504333560478459367327673888885685939774482261657031410861888997358776406721580210683662156431360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (33035117368469982470917874915103927654643068997289392516369651044893678051040502487881438626183098405816505647817328587614239597068669930145414372509351936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-108501664902968738210093150573566287575150016061021416121408836737830520505035024532685420237792654688774361649269594075719896791705606837817351670395548956892653 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 346398312297607803394251816069800160443950107169017220472448232140504333560478459367327673888885685939774482261657031410861888997358776406721580210683662156431360) * (33035117368469982470917874915103927654643068997289392516369651044893678051040502487881438626183098405816505647817328587614239597068669930145414372509351936000000000000000000000 : Int) = (127041665670003217770611693608782917158828299156157791553453766568156932062695097529517469672567866694773235343281281864243310443949738137601891095885956715986352567519265171363 : Int) * 346398312297607803394251816069800160443950107169017220472448232140504333560478459367327673888885685939774482261657031410861888997358776406721580210683662156431360 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082F04LogY) * q11EdgeS003G028082F04LogP6) / ((1 : Rat) - (q11EdgeS003G028082F04LogY ^ 2))))) + ((q11EdgeS003G028082F04LogUp - q11EdgeS003G028082F04LogDown) / q11EdgeS003G028082F04LogDown)) + ((q11EdgeS003G028082F04LogK : Rat) * L2.hi)) = N3.frac (127041665670003217770611693608782917158828299156157791553453766568156932062695097529517469672567866694773235343281281864243310443949738137601891095885956715986352567519265171363) (33035117368469982470917874915103927654643068997289392516369651044893678051040502487881438626183098405816505647817328587614239597068669930145414372509351936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (33035117368469982470917874915103927654643068997289392516369651044893678051040502487881438626183098405816505647817328587614239597068669930145414372509351936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4228342434917 : Int) * 33035117368469982470917874915103927654643068997289392516369651044893678051040502487881438626183098405816505647817328587614239597068669930145414372509351936000000000000000000000 ≤ (127041665665807365838560687386464485806898277991357992216749890229052577925759334933465598867152253287697686597520456890440617345073322532602544087268216998206941301071806715997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20984474501401258783261859813887019393118057423602337607569511724254738526142781877297926861146539828810894488532045177131563808840371292960636387778553931545495767110408732672 rfl
  have hInt115 : (127041665665807365838560687386464485806898277991357992216749890229052577925759334933465598867152253287697686597520456890440617345073322532602544087268216998206941301071806715997 : Int) * 1099511627776 < ((4228342434917 : Int)+1) * 33035117368469982470917874915103927654643068997289392516369651044893678051040502487881438626183098405816505647817328587614239597068669930145414372509351936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12050642867068723687656015101216908261525011573687054908800139320638939524897720610583511765036558577005611159285283410482675788228298637184777984730798004454504232889591267327 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082F04LogY) * q11EdgeS003G028082F04LogP6) / ((1 : Rat) - (q11EdgeS003G028082F04LogY ^ 2))))) + ((q11EdgeS003G028082F04LogK : Rat) * L2.lo))) = N3.frac (4228342434917) 1099511627776 := root129_rdn_cert (4228342434917 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (33035117368469982470917874915103927654643068997289392516369651044893678051040502487881438626183098405816505647817328587614239597068669930145414372509351936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4228342435058 : Int)-1) * 33035117368469982470917874915103927654643068997289392516369651044893678051040502487881438626183098405816505647817328587614239597068669930145414372509351936000000000000000000000 < (127041665670003217770611693608782917158828299156157791553453766568156932062695097529517469672567866694773235343281281864243310443949738137601891095885956715986352567519265171363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9456030632080110614802368066827037894247319660531561413458544470539748113360453766469772614678680274419950312537688709307458728346453934969921081996612562144194804715710578687 rfl
  have hInt119 : (127041665670003217770611693608782917158828299156157791553453766568156932062695097529517469672567866694773235343281281864243310443949738137601891095885956715986352567519265171363 : Int) * 1099511627776 ≤ (4228342435058 : Int) * 33035117368469982470917874915103927654643068997289392516369651044893678051040502487881438626183098405816505647817328587614239597068669930145414372509351936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23579086736389871856115506848276889760395749336757831102911106574353929937680048721411666011504418131396555335279639878306780868722215995175493290512739373855805195284289421312 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082F04LogY) * q11EdgeS003G028082F04LogP6) / ((1 : Rat) - (q11EdgeS003G028082F04LogY ^ 2))))) + ((q11EdgeS003G028082F04LogUp - q11EdgeS003G028082F04LogDown) / q11EdgeS003G028082F04LogDown)) + ((q11EdgeS003G028082F04LogK : Rat) * L2.hi))) = N3.frac (4228342435058) 1099511627776 := root129_rup_cert (4228342435058 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G028082F04LogPositive.lo = N3.frac (4228342434917) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G028082F04LogPositive.hi = N3.frac (2114171217529) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4228342434917 : Int) * 1099511627776 = (4228342434917 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082F04LogY) * q11EdgeS003G028082F04LogP6) / ((1 : Rat) - (q11EdgeS003G028082F04LogY ^ 2))))) + ((q11EdgeS003G028082F04LogK : Rat) * L2.lo))) = q11EdgeS003G028082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4228342435058 : Int) * 549755813888 = (2114171217529 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G028082F04LogY * q11EdgeS003G028082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082F04LogY) * q11EdgeS003G028082F04LogP6) / ((1 : Rat) - (q11EdgeS003G028082F04LogY ^ 2))))) + ((q11EdgeS003G028082F04LogUp - q11EdgeS003G028082F04LogDown) / q11EdgeS003G028082F04LogDown)) + ((q11EdgeS003G028082F04LogK : Rat) * L2.hi))) = q11EdgeS003G028082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G028082F04LogValue : QI := ⟨((4228342434917 : Rat) / 1099511627776), ((2114171217529 : Rat) / 549755813888)⟩
theorem q11EdgeS003G028082F04LogValue_exact : logI q11EdgeS003G028082F04LogArgument = q11EdgeS003G028082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G028082F04LogArgument q11EdgeS003G028082F04LogK q11EdgeS003G028082F04LogPositive q11EdgeS003G028082F04LogValue q11EdgeS003G028082F04LogK_exact q11EdgeS003G028082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F04LogArgument = N3.frac (1990239953604585125724235141873357668343481) (42536198730805878937137606755112025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42536198730805878937137606755112025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42536198730805878937137606755112024999999 rfl
  have hInt7 : (0 : Int) * 42536198730805878937137606755112025000000 < (1990239953604585125724235141873357668343481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1990239953604585125724235141873357668343480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G028082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082F04LogPositive.lo = N3.frac (4228342434917) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G028082F04LogPositive.hi = N3.frac (2114171217529) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G028082F04LogValue.lo = N3.frac (4228342434917) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G028082F04LogValue.hi = N3.frac (2114171217529) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4228342434917 : Int) * 1099511627776 = (4228342434917 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G028082F04LogPositive.lo = q11EdgeS003G028082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2114171217529 : Int) * 549755813888 = (2114171217529 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G028082F04LogPositive.hi = q11EdgeS003G028082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G028082F04AtanMagnitude : Rat := ((1408436051132366369941 : Rat) / 80918746130000000000)
def q11EdgeS003G028082F04AtanReduced : Rat := ((80918746130000000000 : Rat) / 1408436051132366369941)
def q11EdgeS003G028082F04AtanRatio : Rat := ((80918746130000000000 : Rat) / 1408436051132366369941)
def q11EdgeS003G028082F04AtanDown : Rat := ((31585069909 : Rat) / 549755813888)
def q11EdgeS003G028082F04AtanUp : Rat := ((63170139819 : Rat) / 1099511627776)
def q11EdgeS003G028082F04AtanIndex : Nat := 0
theorem q11EdgeS003G028082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G028082F04AtanArgument = q11EdgeS003G028082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G028082F04AtanArgument = N3.frac (1408436051132366369941) (80918746130000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (0 : Int) * 80918746130000000000 ≤ (1408436051132366369941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1408436051132366369941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G028082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G028082F04AtanMagnitude = N3.frac (1408436051132366369941) (80918746130000000000) := rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1408436051132366369941 : Int) * 80918746130000000000 = (1408436051132366369941 : Int) * 80918746130000000000 := rfl
  have hBridge11 : q11EdgeS003G028082F04AtanArgument = q11EdgeS003G028082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G028082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G028082F04AtanMagnitude = q11EdgeS003G028082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G028082F04AtanMagnitude = N3.frac (1408436051132366369941) (80918746130000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (1 : Int) * 80918746130000000000 < (1408436051132366369941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1327517305002366369940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G028082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1408436051132366369941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1408436051132366369941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 80918746130000000000 * (1408436051132366369941 : Int) = (80918746130000000000 : Int) * 1 * (1408436051132366369941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G028082F04AtanMagnitude) = N3.frac (80918746130000000000) (1408436051132366369941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G028082F04AtanReduced = N3.frac (80918746130000000000) (1408436051132366369941) := rfl
  have hInt14 : (1408436051132366369941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1408436051132366369941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (80918746130000000000 : Int) * 1408436051132366369941 = (80918746130000000000 : Int) * 1408436051132366369941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G028082F04AtanMagnitude) = q11EdgeS003G028082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G028082F04AtanIndex_exact : atIdx q11EdgeS003G028082F04AtanReduced = q11EdgeS003G028082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G028082F04AtanReduced = N3.frac (80918746130000000000) (1408436051132366369941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1408436051132366369941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1408436051132366369940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (80918746130000000000 : Int) * 8 < (1 : Int) * 1408436051132366369941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 761086082092366369940 rfl
  have hBridge13 : q11EdgeS003G028082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G028082F04AtanIndex]
theorem q11EdgeS003G028082F04AtanRatio_exact : (q11EdgeS003G028082F04AtanReduced - (q11EdgeS003G028082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G028082F04AtanReduced * ((q11EdgeS003G028082F04AtanIndex : Rat) / 4)) = q11EdgeS003G028082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G028082F04AtanReduced = N3.frac (80918746130000000000) (1408436051132366369941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G028082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G028082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G028082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G028082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1408436051132366369941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1408436051132366369941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((80918746130000000000 : Int) * 1 - (0 : Int) * 1408436051132366369941) * (1408436051132366369941 : Int) = (80918746130000000000 : Int) * 1408436051132366369941 * 1 := rfl
  have hBridge16 : (q11EdgeS003G028082F04AtanReduced - ((q11EdgeS003G028082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (80918746130000000000) (1408436051132366369941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1408436051132366369941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80918746130000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1408436051132366369941 * 1 := rfl
  have hBridge22 : (q11EdgeS003G028082F04AtanReduced * ((q11EdgeS003G028082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G028082F04AtanReduced * ((q11EdgeS003G028082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1408436051132366369941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1408436051132366369941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (80918746130000000000 : Int) * 1 * (1408436051132366369941 : Int) = (80918746130000000000 : Int) * 1408436051132366369941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082F04AtanReduced - ((q11EdgeS003G028082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082F04AtanReduced * ((q11EdgeS003G028082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (80918746130000000000) (1408436051132366369941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G028082F04AtanRatio = N3.frac (80918746130000000000) (1408436051132366369941) := rfl
  have hInt35 : (1408436051132366369941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1408436051132366369941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (80918746130000000000 : Int) * 1408436051132366369941 = (80918746130000000000 : Int) * 1408436051132366369941 := rfl
  have hBridge38 : ((q11EdgeS003G028082F04AtanReduced - ((q11EdgeS003G028082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082F04AtanReduced * ((q11EdgeS003G028082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G028082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G028082F04AtanDown_exact : rdn q11EdgeS003G028082F04AtanRatio = q11EdgeS003G028082F04AtanDown := by
  have hBridge1 : q11EdgeS003G028082F04AtanRatio = N3.frac (80918746130000000000) (1408436051132366369941) := rfl
  have hInt2 : 0 < (1408436051132366369941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (63170139818 : Int) * 1408436051132366369941 ≤ (80918746130000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 245819692505917589262 rfl
  have hInt4 : (80918746130000000000 : Int) * 1099511627776 < ((63170139818 : Int)+1) * 1408436051132366369941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162616358626448780678 rfl
  have hBridge5 : (rdn q11EdgeS003G028082F04AtanRatio) = N3.frac (63170139818) 1099511627776 := root129_rdn_cert (63170139818 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082F04AtanDown = N3.frac (31585069909) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63170139818 : Int) * 549755813888 = (31585069909 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G028082F04AtanRatio) = q11EdgeS003G028082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G028082F04AtanUp_exact : rup q11EdgeS003G028082F04AtanRatio = q11EdgeS003G028082F04AtanUp := by
  have hBridge1 : q11EdgeS003G028082F04AtanRatio = N3.frac (80918746130000000000) (1408436051132366369941) := rfl
  have hInt2 : 0 < (1408436051132366369941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((63170139819 : Int)-1) * 1408436051132366369941 < (80918746130000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245819692505917589261 rfl
  have hInt4 : (80918746130000000000 : Int) * 1099511627776 ≤ (63170139819 : Int) * 1408436051132366369941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1162616358626448780679 rfl
  have hBridge5 : (rup q11EdgeS003G028082F04AtanRatio) = N3.frac (63170139819) 1099511627776 := root129_rup_cert (63170139819 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082F04AtanUp = N3.frac (63170139819) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63170139819 : Int) * 1099511627776 = (63170139819 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G028082F04AtanRatio) = q11EdgeS003G028082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G028082F04AtanH0 : Rat := ((8728193885493646272443761238913313096441609191733144721048238176473432306639516853884680214893562667404607543487425302717 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G028082F04AtanH1 : Rat := ((9617931601131969373069155286696413010244229257247305307242211223591380852373340680313032694240603 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G028082F04AtanH2 : Rat := ((19086648922828745447282177146140599178280844188107262350246393058745709517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G028082F04AtanH3 : Rat := ((9019887724114866784169699097093377009160053025679 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G028082F04AtanH4 : Rat := ((3315567454169822475027455 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G028082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082F04AtanP1 : Rat := ((997616641156417268281 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G028082F04AtanP2 : Rat := ((995238962712211820578240490058490328694961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G028082F04AtanP3 : Rat := ((992866951128953565960019147116631094528068701571324587349832041 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G028082F04AtanP4 : Rat := ((990500592900479350580082287595738292013684271788519849931131736892624578157386791521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G028082F04AtanP5 : Rat := ((988139874552816053987766935768041784947687624150363407513694753749887601598901344226805723372226073045401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G028082F04AtanP6 : Rat := ((985784782644103868727232219172424921331287574984336584190437209531999946713480588070821664024951169028553343809766590910225681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G028082F04AtanH6_exact : hsum (-q11EdgeS003G028082F04AtanDown ^ 2) 6 0 = q11EdgeS003G028082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G028082F04AtanDown = N3.frac (31585069909) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31585069909 : Int) * (31585069909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (997616641156417268281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F04AtanDown ^ 2) = (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) := pow_two q11EdgeS003G028082F04AtanDown
  have hBridge8 : (q11EdgeS003G028082F04AtanDown ^ 2) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F04AtanDown ^ 2)) = N3.frac (-997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G028082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G028082F04AtanH5_exact : hsum (-q11EdgeS003G028082F04AtanDown ^ 2) 5 1 = q11EdgeS003G028082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G028082F04AtanDown = N3.frac (31585069909) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31585069909 : Int) * (31585069909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (997616641156417268281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F04AtanDown ^ 2) = (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) := pow_two q11EdgeS003G028082F04AtanDown
  have hBridge8 : (q11EdgeS003G028082F04AtanDown ^ 2) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F04AtanDown ^ 2)) = N3.frac (-997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-997616641156417268281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F04AtanDown ^ 2)) * q11EdgeS003G028082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082F04AtanDown ^ 2)) * q11EdgeS003G028082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082F04AtanDown ^ 2)) * q11EdgeS003G028082F04AtanH6)) = q11EdgeS003G028082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F04AtanDown ^ 2) 5 0 q11EdgeS003G028082F04AtanH6 q11EdgeS003G028082F04AtanH5 q11EdgeS003G028082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_43a6769aea181ab3 : q11EdgeS003G028082F04AtanH4 = N3.frac (3315567454169822475027455) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G028082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F04AtanH4_exact : hsum (-q11EdgeS003G028082F04AtanDown ^ 2) 4 2 = q11EdgeS003G028082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G028082F04AtanDown = N3.frac (31585069909) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31585069909 : Int) * (31585069909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (997616641156417268281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F04AtanDown ^ 2) = (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) := pow_two q11EdgeS003G028082F04AtanDown
  have hBridge8 : (q11EdgeS003G028082F04AtanDown ^ 2) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F04AtanDown ^ 2)) = N3.frac (-997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F04AtanH4 = N3.frac (3315567454169822475027455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_43a6769aea181ab3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-997616641156417268281 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-997616641156417268281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F04AtanDown ^ 2)) * q11EdgeS003G028082F04AtanH5) = N3.frac (-997616641156417268281) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-997616641156417268281 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315567454169822475027455 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082F04AtanDown ^ 2)) * q11EdgeS003G028082F04AtanH5)) = N3.frac (3315567454169822475027455) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3315567454169822475027455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315567454169822475027455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082F04AtanDown ^ 2)) * q11EdgeS003G028082F04AtanH5)) = q11EdgeS003G028082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F04AtanDown ^ 2) 4 1 q11EdgeS003G028082F04AtanH5 q11EdgeS003G028082F04AtanH4 q11EdgeS003G028082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_af93ab5529f99bb8 : q11EdgeS003G028082F04AtanH3 = N3.frac (9019887724114866784169699097093377009160053025679) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G028082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F04AtanH3_exact : hsum (-q11EdgeS003G028082F04AtanDown ^ 2) 3 3 = q11EdgeS003G028082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G028082F04AtanDown = N3.frac (31585069909) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31585069909 : Int) * (31585069909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (997616641156417268281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F04AtanDown ^ 2) = (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) := pow_two q11EdgeS003G028082F04AtanDown
  have hBridge8 : (q11EdgeS003G028082F04AtanDown ^ 2) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F04AtanDown ^ 2)) = N3.frac (-997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F04AtanH3 = N3.frac (9019887724114866784169699097093377009160053025679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_af93ab5529f99bb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F04AtanH4 = N3.frac (3315567454169822475027455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_43a6769aea181ab3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-997616641156417268281 : Int) * (3315567454169822475027455 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3307665267156431745085829334089167851575654855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F04AtanDown ^ 2)) * q11EdgeS003G028082F04AtanH4) = N3.frac (-3307665267156431745085829334089167851575654855) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3307665267156431745085829334089167851575654855 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9019887724114866784169699097093377009160053025679 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082F04AtanDown ^ 2)) * q11EdgeS003G028082F04AtanH4)) = N3.frac (9019887724114866784169699097093377009160053025679) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9019887724114866784169699097093377009160053025679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9019887724114866784169699097093377009160053025679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082F04AtanDown ^ 2)) * q11EdgeS003G028082F04AtanH4)) = q11EdgeS003G028082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F04AtanDown ^ 2) 3 2 q11EdgeS003G028082F04AtanH4 q11EdgeS003G028082F04AtanH3 q11EdgeS003G028082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_da938e197d905f7d : q11EdgeS003G028082F04AtanH2 = N3.frac (19086648922828745447282177146140599178280844188107262350246393058745709517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G028082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F04AtanH2_exact : hsum (-q11EdgeS003G028082F04AtanDown ^ 2) 2 4 = q11EdgeS003G028082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G028082F04AtanDown = N3.frac (31585069909) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31585069909 : Int) * (31585069909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (997616641156417268281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F04AtanDown ^ 2) = (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) := pow_two q11EdgeS003G028082F04AtanDown
  have hBridge8 : (q11EdgeS003G028082F04AtanDown ^ 2) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F04AtanDown ^ 2)) = N3.frac (-997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F04AtanH2 = N3.frac (19086648922828745447282177146140599178280844188107262350246393058745709517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_da938e197d905f7d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F04AtanH3 = N3.frac (9019887724114866784169699097093377009160053025679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_af93ab5529f99bb8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-997616641156417268281 : Int) * (9019887724114866784169699097093377009160053025679 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-8998390094939474297393220818263075182725976549809836132824817925187799 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F04AtanDown ^ 2)) * q11EdgeS003G028082F04AtanH3) = N3.frac (-8998390094939474297393220818263075182725976549809836132824817925187799) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-8998390094939474297393220818263075182725976549809836132824817925187799 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19086648922828745447282177146140599178280844188107262350246393058745709517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082F04AtanDown ^ 2)) * q11EdgeS003G028082F04AtanH3)) = N3.frac (19086648922828745447282177146140599178280844188107262350246393058745709517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19086648922828745447282177146140599178280844188107262350246393058745709517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19086648922828745447282177146140599178280844188107262350246393058745709517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082F04AtanDown ^ 2)) * q11EdgeS003G028082F04AtanH3)) = q11EdgeS003G028082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F04AtanDown ^ 2) 2 3 q11EdgeS003G028082F04AtanH3 q11EdgeS003G028082F04AtanH2 q11EdgeS003G028082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_32a4f558c6e8c772 : q11EdgeS003G028082F04AtanH1 = N3.frac (9617931601131969373069155286696413010244229257247305307242211223591380852373340680313032694240603) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G028082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F04AtanH1_exact : hsum (-q11EdgeS003G028082F04AtanDown ^ 2) 1 5 = q11EdgeS003G028082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G028082F04AtanDown = N3.frac (31585069909) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31585069909 : Int) * (31585069909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (997616641156417268281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F04AtanDown ^ 2) = (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) := pow_two q11EdgeS003G028082F04AtanDown
  have hBridge8 : (q11EdgeS003G028082F04AtanDown ^ 2) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F04AtanDown ^ 2)) = N3.frac (-997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F04AtanH1 = N3.frac (9617931601131969373069155286696413010244229257247305307242211223591380852373340680313032694240603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_32a4f558c6e8c772
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F04AtanH2 = N3.frac (19086648922828745447282177146140599178280844188107262350246393058745709517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_da938e197d905f7d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-997616641156417268281 : Int) * (19086648922828745447282177146140599178280844188107262350246393058745709517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-19041158589324162736509051685745944310941536978999182167292905450274551051033676235878283930277 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F04AtanDown ^ 2)) * q11EdgeS003G028082F04AtanH2) = N3.frac (-19041158589324162736509051685745944310941536978999182167292905450274551051033676235878283930277) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-19041158589324162736509051685745944310941536978999182167292905450274551051033676235878283930277 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9617931601131969373069155286696413010244229257247305307242211223591380852373340680313032694240603 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082F04AtanDown ^ 2)) * q11EdgeS003G028082F04AtanH2)) = N3.frac (9617931601131969373069155286696413010244229257247305307242211223591380852373340680313032694240603) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9617931601131969373069155286696413010244229257247305307242211223591380852373340680313032694240603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9617931601131969373069155286696413010244229257247305307242211223591380852373340680313032694240603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082F04AtanDown ^ 2)) * q11EdgeS003G028082F04AtanH2)) = q11EdgeS003G028082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F04AtanDown ^ 2) 1 4 q11EdgeS003G028082F04AtanH2 q11EdgeS003G028082F04AtanH1 q11EdgeS003G028082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5989bed2af46822a : q11EdgeS003G028082F04AtanH0 = N3.frac (8728193885493646272443761238913313096441609191733144721048238176473432306639516853884680214893562667404607543487425302717) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G028082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F04AtanH0_exact : hsum (-q11EdgeS003G028082F04AtanDown ^ 2) 0 6 = q11EdgeS003G028082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G028082F04AtanDown = N3.frac (31585069909) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31585069909 : Int) * (31585069909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (997616641156417268281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082F04AtanDown ^ 2) = (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) := pow_two q11EdgeS003G028082F04AtanDown
  have hBridge8 : (q11EdgeS003G028082F04AtanDown ^ 2) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082F04AtanDown ^ 2)) = N3.frac (-997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082F04AtanH0 = N3.frac (8728193885493646272443761238913313096441609191733144721048238176473432306639516853884680214893562667404607543487425302717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5989bed2af46822a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082F04AtanH1 = N3.frac (9617931601131969373069155286696413010244229257247305307242211223591380852373340680313032694240603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_32a4f558c6e8c772
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-997616641156417268281 : Int) * (9617931601131969373069155286696413010244229257247305307242211223591380852373340680313032694240603 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-9595008618793437671238693694534700972873788885272732035975368852098953407704571302547469789716225100670279643014213443 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082F04AtanDown ^ 2)) * q11EdgeS003G028082F04AtanH1) = N3.frac (-9595008618793437671238693694534700972873788885272732035975368852098953407704571302547469789716225100670279643014213443) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-9595008618793437671238693694534700972873788885272732035975368852098953407704571302547469789716225100670279643014213443 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8728193885493646272443761238913313096441609191733144721048238176473432306639516853884680214893562667404607543487425302717 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082F04AtanDown ^ 2)) * q11EdgeS003G028082F04AtanH1)) = N3.frac (8728193885493646272443761238913313096441609191733144721048238176473432306639516853884680214893562667404607543487425302717) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8728193885493646272443761238913313096441609191733144721048238176473432306639516853884680214893562667404607543487425302717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8728193885493646272443761238913313096441609191733144721048238176473432306639516853884680214893562667404607543487425302717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082F04AtanDown ^ 2)) * q11EdgeS003G028082F04AtanH1)) = q11EdgeS003G028082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082F04AtanDown ^ 2) 0 5 q11EdgeS003G028082F04AtanH1 q11EdgeS003G028082F04AtanH0 q11EdgeS003G028082F04AtanH1_exact hBridge33
theorem q11EdgeS003G028082F04AtanP0_exact : (q11EdgeS003G028082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G028082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G028082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5d9d7a096e51ac72 : q11EdgeS003G028082F04AtanP1 = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G028082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F04AtanP1_exact : (q11EdgeS003G028082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G028082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G028082F04AtanP1 = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5d9d7a096e51ac72
  have hBridge2 : q11EdgeS003G028082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082F04AtanDown = N3.frac (31585069909) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31585069909 : Int) * (31585069909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (997616641156417268281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F04AtanDown ^ 2) = (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) := pow_two q11EdgeS003G028082F04AtanDown
  have hBridge10 : (q11EdgeS003G028082F04AtanDown ^ 2) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (997616641156417268281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (997616641156417268281 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F04AtanP0 * (q11EdgeS003G028082F04AtanDown ^ 2)) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (997616641156417268281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (997616641156417268281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F04AtanP0 * (q11EdgeS003G028082F04AtanDown ^ 2)) = q11EdgeS003G028082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F04AtanDown ^ 2) 0 q11EdgeS003G028082F04AtanP0 q11EdgeS003G028082F04AtanP1 q11EdgeS003G028082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_420bb7670f7f0498 : q11EdgeS003G028082F04AtanP2 = N3.frac (995238962712211820578240490058490328694961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G028082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F04AtanP2_exact : (q11EdgeS003G028082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G028082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G028082F04AtanP2 = N3.frac (995238962712211820578240490058490328694961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_420bb7670f7f0498
  have hBridge2 : q11EdgeS003G028082F04AtanP1 = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5d9d7a096e51ac72
  have hBridge3 : q11EdgeS003G028082F04AtanDown = N3.frac (31585069909) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31585069909 : Int) * (31585069909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (997616641156417268281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F04AtanDown ^ 2) = (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) := pow_two q11EdgeS003G028082F04AtanDown
  have hBridge10 : (q11EdgeS003G028082F04AtanDown ^ 2) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (997616641156417268281 : Int) * (997616641156417268281 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (995238962712211820578240490058490328694961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F04AtanP1 * (q11EdgeS003G028082F04AtanDown ^ 2)) = N3.frac (995238962712211820578240490058490328694961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (995238962712211820578240490058490328694961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (995238962712211820578240490058490328694961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F04AtanP1 * (q11EdgeS003G028082F04AtanDown ^ 2)) = q11EdgeS003G028082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F04AtanDown ^ 2) 1 q11EdgeS003G028082F04AtanP1 q11EdgeS003G028082F04AtanP2 q11EdgeS003G028082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0d7837ddd4380d2c : q11EdgeS003G028082F04AtanP3 = N3.frac (992866951128953565960019147116631094528068701571324587349832041) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G028082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F04AtanP3_exact : (q11EdgeS003G028082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G028082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G028082F04AtanP3 = N3.frac (992866951128953565960019147116631094528068701571324587349832041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0d7837ddd4380d2c
  have hBridge2 : q11EdgeS003G028082F04AtanP2 = N3.frac (995238962712211820578240490058490328694961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_420bb7670f7f0498
  have hBridge3 : q11EdgeS003G028082F04AtanDown = N3.frac (31585069909) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31585069909 : Int) * (31585069909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (997616641156417268281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F04AtanDown ^ 2) = (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) := pow_two q11EdgeS003G028082F04AtanDown
  have hBridge10 : (q11EdgeS003G028082F04AtanDown ^ 2) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (995238962712211820578240490058490328694961 : Int) * (997616641156417268281 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (992866951128953565960019147116631094528068701571324587349832041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F04AtanP2 * (q11EdgeS003G028082F04AtanDown ^ 2)) = N3.frac (992866951128953565960019147116631094528068701571324587349832041) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (992866951128953565960019147116631094528068701571324587349832041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (992866951128953565960019147116631094528068701571324587349832041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F04AtanP2 * (q11EdgeS003G028082F04AtanDown ^ 2)) = q11EdgeS003G028082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F04AtanDown ^ 2) 2 q11EdgeS003G028082F04AtanP2 q11EdgeS003G028082F04AtanP3 q11EdgeS003G028082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7b3b16fb439cda10 : q11EdgeS003G028082F04AtanP4 = N3.frac (990500592900479350580082287595738292013684271788519849931131736892624578157386791521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G028082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F04AtanP4_exact : (q11EdgeS003G028082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G028082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G028082F04AtanP4 = N3.frac (990500592900479350580082287595738292013684271788519849931131736892624578157386791521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7b3b16fb439cda10
  have hBridge2 : q11EdgeS003G028082F04AtanP3 = N3.frac (992866951128953565960019147116631094528068701571324587349832041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0d7837ddd4380d2c
  have hBridge3 : q11EdgeS003G028082F04AtanDown = N3.frac (31585069909) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31585069909 : Int) * (31585069909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (997616641156417268281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F04AtanDown ^ 2) = (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) := pow_two q11EdgeS003G028082F04AtanDown
  have hBridge10 : (q11EdgeS003G028082F04AtanDown ^ 2) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (992866951128953565960019147116631094528068701571324587349832041 : Int) * (997616641156417268281 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (990500592900479350580082287595738292013684271788519849931131736892624578157386791521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F04AtanP3 * (q11EdgeS003G028082F04AtanDown ^ 2)) = N3.frac (990500592900479350580082287595738292013684271788519849931131736892624578157386791521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (990500592900479350580082287595738292013684271788519849931131736892624578157386791521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (990500592900479350580082287595738292013684271788519849931131736892624578157386791521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F04AtanP3 * (q11EdgeS003G028082F04AtanDown ^ 2)) = q11EdgeS003G028082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F04AtanDown ^ 2) 3 q11EdgeS003G028082F04AtanP3 q11EdgeS003G028082F04AtanP4 q11EdgeS003G028082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c0d094e28a5744d1 : q11EdgeS003G028082F04AtanP5 = N3.frac (988139874552816053987766935768041784947687624150363407513694753749887601598901344226805723372226073045401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G028082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F04AtanP5_exact : (q11EdgeS003G028082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G028082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G028082F04AtanP5 = N3.frac (988139874552816053987766935768041784947687624150363407513694753749887601598901344226805723372226073045401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c0d094e28a5744d1
  have hBridge2 : q11EdgeS003G028082F04AtanP4 = N3.frac (990500592900479350580082287595738292013684271788519849931131736892624578157386791521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7b3b16fb439cda10
  have hBridge3 : q11EdgeS003G028082F04AtanDown = N3.frac (31585069909) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31585069909 : Int) * (31585069909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (997616641156417268281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F04AtanDown ^ 2) = (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) := pow_two q11EdgeS003G028082F04AtanDown
  have hBridge10 : (q11EdgeS003G028082F04AtanDown ^ 2) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (990500592900479350580082287595738292013684271788519849931131736892624578157386791521 : Int) * (997616641156417268281 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (988139874552816053987766935768041784947687624150363407513694753749887601598901344226805723372226073045401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F04AtanP4 * (q11EdgeS003G028082F04AtanDown ^ 2)) = N3.frac (988139874552816053987766935768041784947687624150363407513694753749887601598901344226805723372226073045401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (988139874552816053987766935768041784947687624150363407513694753749887601598901344226805723372226073045401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (988139874552816053987766935768041784947687624150363407513694753749887601598901344226805723372226073045401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F04AtanP4 * (q11EdgeS003G028082F04AtanDown ^ 2)) = q11EdgeS003G028082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F04AtanDown ^ 2) 4 q11EdgeS003G028082F04AtanP4 q11EdgeS003G028082F04AtanP5 q11EdgeS003G028082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c0dcf8db875fbf87 : q11EdgeS003G028082F04AtanP6 = N3.frac (985784782644103868727232219172424921331287574984336584190437209531999946713480588070821664024951169028553343809766590910225681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G028082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F04AtanP6_exact : (q11EdgeS003G028082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G028082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G028082F04AtanP6 = N3.frac (985784782644103868727232219172424921331287574984336584190437209531999946713480588070821664024951169028553343809766590910225681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c0dcf8db875fbf87
  have hBridge2 : q11EdgeS003G028082F04AtanP5 = N3.frac (988139874552816053987766935768041784947687624150363407513694753749887601598901344226805723372226073045401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c0d094e28a5744d1
  have hBridge3 : q11EdgeS003G028082F04AtanDown = N3.frac (31585069909) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31585069909 : Int) * (31585069909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (997616641156417268281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082F04AtanDown ^ 2) = (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanDown) := pow_two q11EdgeS003G028082F04AtanDown
  have hBridge10 : (q11EdgeS003G028082F04AtanDown ^ 2) = N3.frac (997616641156417268281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (988139874552816053987766935768041784947687624150363407513694753749887601598901344226805723372226073045401 : Int) * (997616641156417268281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (985784782644103868727232219172424921331287574984336584190437209531999946713480588070821664024951169028553343809766590910225681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082F04AtanP5 * (q11EdgeS003G028082F04AtanDown ^ 2)) = N3.frac (985784782644103868727232219172424921331287574984336584190437209531999946713480588070821664024951169028553343809766590910225681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (985784782644103868727232219172424921331287574984336584190437209531999946713480588070821664024951169028553343809766590910225681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (985784782644103868727232219172424921331287574984336584190437209531999946713480588070821664024951169028553343809766590910225681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082F04AtanP5 * (q11EdgeS003G028082F04AtanDown ^ 2)) = q11EdgeS003G028082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082F04AtanDown ^ 2) 5 q11EdgeS003G028082F04AtanP5 q11EdgeS003G028082F04AtanP6 q11EdgeS003G028082F04AtanP5_exact hBridge19
def q11EdgeS003G028082F04AtanSeries : QI := ⟨((1083151589960152947254283392368337118722760317666416567623493465858271759673387454012397409482312502723269644774747760286319273031443497959130714886198967731 : Rat) / (45045 * 2 ^ 507)), ((1083151589977318588253032667238102731544366510343780746733637770532293645543736356504463632463944539861671837829297389437278363365095485382014191211337040461 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G028082F04AtanShifted : QI := ⟨((1083151589960152947254283392368337118722760317666416567623493465858271759673387454012397409482312502723269644774747760286319273031443497959130714886198967731 : Rat) / (45045 * 2 ^ 507)), ((1083151589977318588253032667238102731544366510343780746733637770532293645543736356504463632463944539861671837829297389437278363365095485382014191211337040461 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G028082F04AtanPositive : QI := ⟨((544803730439226483957526534584610124460703039006978707263235542442486883388761172463122405635679459954095354069670764377743054054705841002255985964227487336018766350882471 : Rat) / (859165191650390625 * 2 ^ 507)), ((544803730439553892578229606141210350053580282731978472078557797288887872770044070654281387816683471469640646158984169508446609588554195173970654214705241805876092809931097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G028082F04AtanValue : QI := ⟨((832004026899 : Rat) / 549755813888), ((208001006725 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_837f37de3adf9227 : q11EdgeS003G028082F04AtanSeries.lo = N3.frac (1083151589960152947254283392368337118722760317666416567623493465858271759673387454012397409482312502723269644774747760286319273031443497959130714886198967731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G028082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b422d075f064ae8a : q11EdgeS003G028082F04AtanSeries.hi = N3.frac (1083151589977318588253032667238102731544366510343780746733637770532293645543736356504463632463944539861671837829297389437278363365095485382014191211337040461) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G028082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F04AtanSeries_exact : atser q11EdgeS003G028082F04AtanRatio = q11EdgeS003G028082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G028082F04AtanRatio q11EdgeS003G028082F04AtanDown q11EdgeS003G028082F04AtanUp q11EdgeS003G028082F04AtanH0 q11EdgeS003G028082F04AtanP6 q11EdgeS003G028082F04AtanSeries
    q11EdgeS003G028082F04AtanDown_exact q11EdgeS003G028082F04AtanUp_exact q11EdgeS003G028082F04AtanH0_exact q11EdgeS003G028082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F04AtanDown = N3.frac (31585069909) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G028082F04AtanUp = N3.frac (63170139819) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G028082F04AtanH0 = N3.frac (8728193885493646272443761238913313096441609191733144721048238176473432306639516853884680214893562667404607543487425302717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5989bed2af46822a
  have hBridge7 : q11EdgeS003G028082F04AtanP6 = N3.frac (985784782644103868727232219172424921331287574984336584190437209531999946713480588070821664024951169028553343809766590910225681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c0dcf8db875fbf87
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (31585069909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31585069909 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G028082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (31585069909 : Int) * (8728193885493646272443761238913313096441609191733144721048238176473432306639516853884680214893562667404607543487425302717 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (275680614052623158490453459001981445341913485457348360886722906565196038486388264691931362811522319844047044849759085848731932642753 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanH0) = N3.frac (275680614052623158490453459001981445341913485457348360886722906565196038486388264691931362811522319844047044849759085848731932642753) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31585069909 : Int) * (985784782644103868727232219172424921331287574984336584190437209531999946713480588070821664024951169028553343809766590910225681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (31136081275042390560406988494638251265302543404863350591641223432343099489529559166931333701299792994078132981367190170872082077352133029 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanP6) = N3.frac (31136081275042390560406988494638251265302543404863350591641223432343099489529559166931333701299792994078132981367190170872082077352133029) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (31136081275042390560406988494638251265302543404863350591641223432343099489529559166931333701299792994078132981367190170872082077352133029 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (31136081275042390560406988494638251265302543404863350591641223432343099489529559166931333701299792994078132981367190170872082077352133029 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanP6) / (13 : Rat)) = N3.frac (31136081275042390560406988494638251265302543404863350591641223432343099489529559166931333701299792994078132981367190170872082077352133029) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((275680614052623158490453459001981445341913485457348360886722906565196038486388264691931362811522319844047044849759085848731932642753 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (31136081275042390560406988494638251265302543404863350591641223432343099489529559166931333701299792994078132981367190170872082077352133029 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1083151589960152947254283392368337118722760317666416567623493465858271759673387454012397409482312502723269644774747760286319273031443497959130714886198967731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanH0) - ((q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanP6) / (13 : Rat))) = N3.frac (1083151589960152947254283392368337118722760317666416567623493465858271759673387454012397409482312502723269644774747760286319273031443497959130714886198967731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((275680614052623158490453459001981445341913485457348360886722906565196038486388264691931362811522319844047044849759085848731932642753 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (31136081275042390560406988494638251265302543404863350591641223432343099489529559166931333701299792994078132981367190170872082077352133029 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1083151589960153163027326628412103702343190585509497836170119261561291359747065840150076871922157529557412194782313209247780833906071382102659510936480858701 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanH0) + ((q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanP6) / (13 : Rat))) = N3.frac (1083151589960153163027326628412103702343190585509497836170119261561291359747065840150076871922157529557412194782313209247780833906071382102659510936480858701) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((63170139819 : Int) * 549755813888 - (31585069909 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G028082F04AtanUp - q11EdgeS003G028082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1083151589960153163027326628412103702343190585509497836170119261561291359747065840150076871922157529557412194782313209247780833906071382102659510936480858701 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1083151589977318588253032667238102731544366510343780746733637770532293645543736356504463632463944539861671837829297389437278363365095485382014191211337040461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanH0) + ((q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G028082F04AtanUp - q11EdgeS003G028082F04AtanDown)) = N3.frac (1083151589977318588253032667238102731544366510343780746733637770532293645543736356504463632463944539861671837829297389437278363365095485382014191211337040461) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G028082F04AtanSeries.lo = N3.frac (1083151589960152947254283392368337118722760317666416567623493465858271759673387454012397409482312502723269644774747760286319273031443497959130714886198967731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_837f37de3adf9227
  have hBridge52 : q11EdgeS003G028082F04AtanSeries.hi = N3.frac (1083151589977318588253032667238102731544366510343780746733637770532293645543736356504463632463944539861671837829297389437278363365095485382014191211337040461) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b422d075f064ae8a
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1083151589960152947254283392368337118722760317666416567623493465858271759673387454012397409482312502723269644774747760286319273031443497959130714886198967731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1083151589960152947254283392368337118722760317666416567623493465858271759673387454012397409482312502723269644774747760286319273031443497959130714886198967731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanH0) - ((q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanP6) / (13 : Rat))) = q11EdgeS003G028082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1083151589977318588253032667238102731544366510343780746733637770532293645543736356504463632463944539861671837829297389437278363365095485382014191211337040461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1083151589977318588253032667238102731544366510343780746733637770532293645543736356504463632463944539861671837829297389437278363365095485382014191211337040461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanH0) + ((q11EdgeS003G028082F04AtanDown * q11EdgeS003G028082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G028082F04AtanUp - q11EdgeS003G028082F04AtanDown)) = q11EdgeS003G028082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_71468a346cb6739e : q11EdgeS003G028082F04AtanShifted.lo = N3.frac (1083151589960152947254283392368337118722760317666416567623493465858271759673387454012397409482312502723269644774747760286319273031443497959130714886198967731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G028082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff5ad961cbbc4088 : q11EdgeS003G028082F04AtanShifted.hi = N3.frac (1083151589977318588253032667238102731544366510343780746733637770532293645543736356504463632463944539861671837829297389437278363365095485382014191211337040461) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G028082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F04AtanShifted_exact : atanS q11EdgeS003G028082F04AtanReduced = q11EdgeS003G028082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G028082F04AtanReduced q11EdgeS003G028082F04AtanRatio q11EdgeS003G028082F04AtanIndex q11EdgeS003G028082F04AtanSeries q11EdgeS003G028082F04AtanShifted
    q11EdgeS003G028082F04AtanIndex_exact q11EdgeS003G028082F04AtanRatio_exact q11EdgeS003G028082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F04AtanSeries.lo = N3.frac (1083151589960152947254283392368337118722760317666416567623493465858271759673387454012397409482312502723269644774747760286319273031443497959130714886198967731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_837f37de3adf9227
  have hBridge5 : q11EdgeS003G028082F04AtanSeries.hi = N3.frac (1083151589977318588253032667238102731544366510343780746733637770532293645543736356504463632463944539861671837829297389437278363365095485382014191211337040461) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b422d075f064ae8a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1083151589960152947254283392368337118722760317666416567623493465858271759673387454012397409482312502723269644774747760286319273031443497959130714886198967731 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1083151589960152947254283392368337118722760317666416567623493465858271759673387454012397409482312502723269644774747760286319273031443497959130714886198967731 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G028082F04AtanSeries.lo) = N3.frac (1083151589960152947254283392368337118722760317666416567623493465858271759673387454012397409482312502723269644774747760286319273031443497959130714886198967731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1083151589977318588253032667238102731544366510343780746733637770532293645543736356504463632463944539861671837829297389437278363365095485382014191211337040461 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1083151589977318588253032667238102731544366510343780746733637770532293645543736356504463632463944539861671837829297389437278363365095485382014191211337040461 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G028082F04AtanSeries.hi) = N3.frac (1083151589977318588253032667238102731544366510343780746733637770532293645543736356504463632463944539861671837829297389437278363365095485382014191211337040461) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G028082F04AtanShifted.lo = N3.frac (1083151589960152947254283392368337118722760317666416567623493465858271759673387454012397409482312502723269644774747760286319273031443497959130714886198967731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_71468a346cb6739e
  have hBridge17 : q11EdgeS003G028082F04AtanShifted.hi = N3.frac (1083151589977318588253032667238102731544366510343780746733637770532293645543736356504463632463944539861671837829297389437278363365095485382014191211337040461) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff5ad961cbbc4088
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1083151589960152947254283392368337118722760317666416567623493465858271759673387454012397409482312502723269644774747760286319273031443497959130714886198967731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1083151589960152947254283392368337118722760317666416567623493465858271759673387454012397409482312502723269644774747760286319273031443497959130714886198967731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G028082F04AtanSeries.lo) = q11EdgeS003G028082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1083151589977318588253032667238102731544366510343780746733637770532293645543736356504463632463944539861671837829297389437278363365095485382014191211337040461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1083151589977318588253032667238102731544366510343780746733637770532293645543736356504463632463944539861671837829297389437278363365095485382014191211337040461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G028082F04AtanSeries.hi) = q11EdgeS003G028082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G028082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_02acef1edce919be : q11EdgeS003G028082F04AtanPositive.lo = N3.frac (544803730439226483957526534584610124460703039006978707263235542442486883388761172463122405635679459954095354069670764377743054054705841002255985964227487336018766350882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G028082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74e5c90dd99636ba : q11EdgeS003G028082F04AtanPositive.hi = N3.frac (544803730439553892578229606141210350053580282731978472078557797288887872770044070654281387816683471469640646158984169508446609588554195173970654214705241805876092809931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G028082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082F04AtanPositive_exact : atanP q11EdgeS003G028082F04AtanMagnitude = q11EdgeS003G028082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G028082F04AtanMagnitude q11EdgeS003G028082F04AtanReduced q11EdgeS003G028082F04AtanShifted q11EdgeS003G028082F04AtanPositive
    q11EdgeS003G028082F04AtanReduced_exact q11EdgeS003G028082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F04AtanMagnitude = N3.frac (1408436051132366369941) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (1 : Int) * 80918746130000000000 < (1408436051132366369941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1327517305002366369940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G028082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G028082F04AtanShifted.lo = N3.frac (1083151589960152947254283392368337118722760317666416567623493465858271759673387454012397409482312502723269644774747760286319273031443497959130714886198967731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_71468a346cb6739e
  have hBridge24 : q11EdgeS003G028082F04AtanShifted.hi = N3.frac (1083151589977318588253032667238102731544366510343780746733637770532293645543736356504463632463944539861671837829297389437278363365095485382014191211337040461) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff5ad961cbbc4088
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1083151589977318588253032667238102731544366510343780746733637770532293645543736356504463632463944539861671837829297389437278363365095485382014191211337040461 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (544803730439226483957526534584610124460703039006978707263235542442486883388761172463122405635679459954095354069670764377743054054705841002255985964227487336018766350882471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082F04AtanShifted.hi) = N3.frac (544803730439226483957526534584610124460703039006978707263235542442486883388761172463122405635679459954095354069670764377743054054705841002255985964227487336018766350882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1083151589960152947254283392368337118722760317666416567623493465858271759673387454012397409482312502723269644774747760286319273031443497959130714886198967731 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (544803730439553892578229606141210350053580282731978472078557797288887872770044070654281387816683471469640646158984169508446609588554195173970654214705241805876092809931097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082F04AtanShifted.lo) = N3.frac (544803730439553892578229606141210350053580282731978472078557797288887872770044070654281387816683471469640646158984169508446609588554195173970654214705241805876092809931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G028082F04AtanPositive.lo = N3.frac (544803730439226483957526534584610124460703039006978707263235542442486883388761172463122405635679459954095354069670764377743054054705841002255985964227487336018766350882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02acef1edce919be
  have hBridge46 : q11EdgeS003G028082F04AtanPositive.hi = N3.frac (544803730439553892578229606141210350053580282731978472078557797288887872770044070654281387816683471469640646158984169508446609588554195173970654214705241805876092809931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74e5c90dd99636ba
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (544803730439226483957526534584610124460703039006978707263235542442486883388761172463122405635679459954095354069670764377743054054705841002255985964227487336018766350882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (544803730439226483957526534584610124460703039006978707263235542442486883388761172463122405635679459954095354069670764377743054054705841002255985964227487336018766350882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082F04AtanShifted.hi) = q11EdgeS003G028082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (544803730439553892578229606141210350053580282731978472078557797288887872770044070654281387816683471469640646158984169508446609588554195173970654214705241805876092809931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (544803730439553892578229606141210350053580282731978472078557797288887872770044070654281387816683471469640646158984169508446609588554195173970654214705241805876092809931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082F04AtanShifted.lo) = q11EdgeS003G028082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G028082F04AtanValue_exact : atanI q11EdgeS003G028082F04AtanArgument = q11EdgeS003G028082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G028082F04AtanArgument q11EdgeS003G028082F04AtanMagnitude q11EdgeS003G028082F04AtanPositive q11EdgeS003G028082F04AtanValue
    q11EdgeS003G028082F04AtanMagnitude_exact q11EdgeS003G028082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F04AtanArgument = N3.frac (1408436051132366369941) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (0 : Int) * 80918746130000000000 ≤ (1408436051132366369941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1408436051132366369941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G028082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082F04AtanPositive.lo = N3.frac (544803730439226483957526534584610124460703039006978707263235542442486883388761172463122405635679459954095354069670764377743054054705841002255985964227487336018766350882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02acef1edce919be
  have hBridge10 : q11EdgeS003G028082F04AtanPositive.hi = N3.frac (544803730439553892578229606141210350053580282731978472078557797288887872770044070654281387816683471469640646158984169508446609588554195173970654214705241805876092809931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74e5c90dd99636ba
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1664008053798 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (544803730439226483957526534584610124460703039006978707263235542442486883388761172463122405635679459954095354069670764377743054054705841002255985964227487336018766350882471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 207973196620582508948063451977420704480088301227871340993130155513495733774611354250920626066736263255791748103696991853856617148792954984202524429610065742201263275114496 rfl
  have hInt13 : (544803730439226483957526534584610124460703039006978707263235542442486883388761172463122405635679459954095354069670764377743054054705841002255985964227487336018766350882471 : Int) * 1099511627776 < ((1664008053798 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 152011861808816198412151708895624226700572443313168340262423701117095933361737682186376496269250926096897926423954237146656545256259309493549388473865134257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G028082F04AtanPositive.lo) = N3.frac (1664008053798) 1099511627776 := root129_rdn_cert (1664008053798 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1664008053800 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (544803730439553892578229606141210350053580282731978472078557797288887872770044070654281387816683471469640646158984169508446609588554195173970654214705241805876092809931097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 207977723688312982348368449217648692722200673998976111902632988714154563950360827652722871173801907277460123053262143985760015624295795605072518356223807210190240871350271 rfl
  have hInt17 : (544803730439553892578229606141210350053580282731978472078557797288887872770044070654281387816683471469640646158984169508446609588554195173970654214705241805876092809931097 : Int) * 1099511627776 ≤ (1664008053800 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 152007334741085725011846711655396238458460070542063569352920867916437103185988208784574251162185282075229551474389085014753146780756468872679394547251392789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G028082F04AtanPositive.hi) = N3.frac (1664008053800) 1099511627776 := root129_rup_cert (1664008053800 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G028082F04AtanValue.lo = N3.frac (832004026899) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G028082F04AtanValue.hi = N3.frac (208001006725) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1664008053798 : Int) * 549755813888 = (832004026899 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G028082F04AtanPositive.lo) = q11EdgeS003G028082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1664008053800 : Int) * 137438953472 = (208001006725 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G028082F04AtanPositive.hi) = q11EdgeS003G028082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G028082F04 : EV := ⟨⟨((7581988992109 : Rat) / 1099511627776), ((473874312037 : Rat) / 68719476736)⟩, ⟨((4228342434917 : Rat) / 2199023255552), ((2114171217529 : Rat) / 1099511627776)⟩, ⟨((832004026899 : Rat) / 549755813888), ((208001006725 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G028082F04AtU_exact : edge q11EdgeS003G028082F04U q11EdgeS003G028082Y = q11EdgeS003G028082F04 := by
  refine q11Edge082_exact q11EdgeS003G028082F04U q11EdgeS003G028082Y q11EdgeS003G028082F04LogArgument q11EdgeS003G028082F04AtanArgument q11EdgeS003G028082F04LogValue q11EdgeS003G028082F04AtanValue q11EdgeS003G028082F04
    q11EdgeS003G028082F04LogArgument_exact q11EdgeS003G028082F04AtanArgument_exact q11EdgeS003G028082F04LogValue_exact q11EdgeS003G028082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082F04U = N3.frac (1408436051132366369941) (206243057412379045000) := rfl
  have hBridge5 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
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
  have hInt17 : 0 < (206243057412379045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206243057412379044999 rfl
  have hInt18 : (0 : Int) * 206243057412379045000 ≤ (1408436051132366369941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1408436051132366369941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G028082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (41248611482475809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41248611482475808 rfl
  have hInt22 : (0 : Int) * 41248611482475809 ≤ (16183749226000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16183749226000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G028082F04LogValue.lo = N3.frac (4228342434917) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G028082F04LogValue.hi = N3.frac (2114171217529) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4228342434917 : Int) * (2199023255552 : Int) = (4228342434917 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F04LogValue.lo) = N3.frac (4228342434917) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2114171217529 : Int) * (1099511627776 : Int) = (2114171217529 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F04LogValue.hi) = N3.frac (2114171217529) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G028082F04AtanValue.lo = N3.frac (832004026899) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G028082F04AtanValue.hi = N3.frac (208001006725) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4228342434917 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2029319179365 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F04LogValue.lo) - (1 : Rat)) = N3.frac (2029319179365) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (90706655909193562504264941568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1408436051132366369941 : Int) * (2029319179365 : Int) * (90706655909193562504264941568000 : Int) = (571633258294402980167838824693493 : Int) * 206243057412379045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F04LogValue.lo) - (1 : Rat))) = N3.frac (571633258294402980167838824693493) (90706655909193562504264941568000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6109015080091161267798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16183749226000000 : Int) * (832004026899 : Int) * (6109015080091161267798016 : Int) = (3627409624556997421921875 : Int) * 41248611482475809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G028082Y * q11EdgeS003G028082F04AtanValue.lo) = N3.frac (3627409624556997421921875) (6109015080091161267798016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (90706655909193562504264941568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6109015080091161267798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (90706655909193562504264941568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((571633258294402980167838824693493 : Int) * 6109015080091161267798016 + (3627409624556997421921875 : Int) * 90706655909193562504264941568000) * (90706655909193562504264941568000 : Int) = (625493036399825277888534824693493 : Int) * 90706655909193562504264941568000 * 6109015080091161267798016 := rfl
  have hBridge57 : ((q11EdgeS003G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F04AtanValue.lo)) = N3.frac (625493036399825277888534824693493) (90706655909193562504264941568000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2114171217529 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1014659589753 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F04LogValue.hi) - (1 : Rat)) = N3.frac (1014659589753) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (226766639772983906260662353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1408436051132366369941 : Int) * (1014659589753 : Int) * (226766639772983906260662353920000 : Int) = (1429083145835302192024428890814573 : Int) * 206243057412379045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F04LogValue.hi) - (1 : Rat))) = N3.frac (1429083145835302192024428890814573) (226766639772983906260662353920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (44290359330660919191535616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16183749226000000 : Int) * (208001006725 : Int) * (44290359330660919191535616 : Int) = (26298719778069840194140625 : Int) * 41248611482475809 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G028082Y * q11EdgeS003G028082F04AtanValue.hi) = N3.frac (26298719778069840194140625) (44290359330660919191535616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (226766639772983906260662353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (44290359330660919191535616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (226766639772983906260662353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1429083145835302192024428890814573 : Int) * 44290359330660919191535616 + (26298719778069840194140625 : Int) * 226766639772983906260662353920000) * (226766639772983906260662353920000 : Int) = (1563732591099019773818428890814573 : Int) * 226766639772983906260662353920000 * 44290359330660919191535616 := rfl
  have hBridge77 : ((q11EdgeS003G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F04AtanValue.hi)) = N3.frac (1563732591099019773818428890814573) (226766639772983906260662353920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (90706655909193562504264941568000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7581988992109 : Int) * 90706655909193562504264941568000 ≤ (625493036399825277888534824693493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 342054511627053341190618349568 rfl
  have hInt80 : (625493036399825277888534824693493 : Int) * 1099511627776 < ((7581988992109 : Int)+1) * 90706655909193562504264941568000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90364601397566509163074323218431 rfl
  have hBridge81 : (rdn ((q11EdgeS003G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F04AtanValue.lo))) = N3.frac (7581988992109) 1099511627776 := root129_rdn_cert (7581988992109 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (226766639772983906260662353920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7581988992592 : Int)-1) * 226766639772983906260662353920000 < (1563732591099019773818428890814573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52999941776758156137834005659647 rfl
  have hInt84 : (1563732591099019773818428890814573 : Int) * 1099511627776 ≤ (7581988992592 : Int) * 226766639772983906260662353920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173766697996225750122828348260352 rfl
  have hBridge85 : (rup ((q11EdgeS003G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F04AtanValue.hi))) = N3.frac (7581988992592) 1099511627776 := root129_rup_cert (7581988992592 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G028082F04.g.lo = N3.frac (7581988992109) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7581988992109 : Int) * 1099511627776 = (7581988992109 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F04AtanValue.lo))) = q11EdgeS003G028082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G028082F04.g.hi = N3.frac (473874312037) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7581988992592 : Int) * 68719476736 = (473874312037 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082F04AtanValue.hi))) = q11EdgeS003G028082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G028082F04.l.lo = N3.frac (4228342434917) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4228342434917 : Int) * 2199023255552 = (4228342434917 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F04LogValue.lo) = q11EdgeS003G028082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G028082F04.l.hi = N3.frac (2114171217529) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2114171217529 : Int) * 1099511627776 = (2114171217529 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082F04LogValue.hi) = q11EdgeS003G028082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G028082F04.a.lo = N3.frac (832004026899) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (832004026899 : Int) * 549755813888 = (832004026899 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G028082F04AtanValue.lo = q11EdgeS003G028082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G028082F04.a.hi = N3.frac (208001006725) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (208001006725 : Int) * 137438953472 = (208001006725 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G028082F04AtanValue.hi = q11EdgeS003G028082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G028082F04_exact : edge (q11EdgeS003G028082X + frequencyEdge 4) q11EdgeS003G028082Y = q11EdgeS003G028082F04 := by
  rw [q11EdgeS003G028082F04U_exact]
  exact q11EdgeS003G028082F04AtU_exact

end Li2Lean.P0.Q11Data
end
