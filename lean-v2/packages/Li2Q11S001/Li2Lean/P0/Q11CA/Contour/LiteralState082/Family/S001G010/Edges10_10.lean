/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G010.Coordinates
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
def q11EdgeS001G010082F01U : Rat := ((1221383456160815922949 : Rat) / 312969296311169005000)
def q11EdgeS001G010082F01LogArgument : Rat := ((1492546620978777682503576674561938704856601 : Rat) / 97949780433508304960567109672690025000000)
def q11EdgeS001G010082F01AtanArgument : Rat := ((1221383456160815922949 : Rat) / 27732183387500000000)
theorem q11EdgeS001G010082F01U_exact : q11EdgeS001G010082X + frequencyEdge 1 = q11EdgeS001G010082F01U := by
  have hBridge1 : q11EdgeS001G010082X = N3.frac (751929511694062415449) (312969296311169005000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751929511694062415449 : Int) * 2 + (3 : Int) * 312969296311169005000) * (312969296311169005000 : Int) = (1221383456160815922949 : Int) * 312969296311169005000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G010082X + frequencyEdge 1) = N3.frac (1221383456160815922949) (312969296311169005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G010082F01U = N3.frac (1221383456160815922949) (312969296311169005000) := rfl
  have hInt9 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1221383456160815922949 : Int) * 312969296311169005000 = (1221383456160815922949 : Int) * 312969296311169005000 := rfl
  have hBridge12 : (q11EdgeS001G010082X + frequencyEdge 1) = q11EdgeS001G010082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G010082F01LogArgument_exact : q11EdgeS001G010082F01U ^ 2 + q11EdgeS001G010082Y ^ 2 = q11EdgeS001G010082F01LogArgument := by
  have hBridge1 : q11EdgeS001G010082F01U = N3.frac (1221383456160815922949) (312969296311169005000) := rfl
  have hInt2 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1221383456160815922949 : Int) * (1221383456160815922949 : Int) * (97949780433508304960567109672690025000000 : Int) = (1491777546983339751528420424561938704856601 : Int) * 312969296311169005000 * 312969296311169005000 := rfl
  have hBridge6 : (q11EdgeS001G010082F01U * q11EdgeS001G010082F01U) = N3.frac (1491777546983339751528420424561938704856601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F01U ^ 2) = (q11EdgeS001G010082F01U * q11EdgeS001G010082F01U) := pow_two q11EdgeS001G010082F01U
  have hBridge8 : (q11EdgeS001G010082F01U ^ 2) = N3.frac (1491777546983339751528420424561938704856601) (97949780433508304960567109672690025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt10 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3917991217340332198422684386907601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5546436677500000 : Int) * (5546436677500000 : Int) * (3917991217340332198422684386907601 : Int) = (30762959817517239006250000000000 : Int) * 62593859262233801 * 62593859262233801 := rfl
  have hBridge14 : (q11EdgeS001G010082Y * q11EdgeS001G010082Y) = N3.frac (30762959817517239006250000000000) (3917991217340332198422684386907601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G010082Y ^ 2) = (q11EdgeS001G010082Y * q11EdgeS001G010082Y) := pow_two q11EdgeS001G010082Y
  have hBridge16 : (q11EdgeS001G010082Y ^ 2) = N3.frac (30762959817517239006250000000000) (3917991217340332198422684386907601) := hBridge15.trans hBridge14
  have hInt17 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3917991217340332198422684386907601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1491777546983339751528420424561938704856601 : Int) * 3917991217340332198422684386907601 + (30762959817517239006250000000000 : Int) * 97949780433508304960567109672690025000000) * (97949780433508304960567109672690025000000 : Int) = (1492546620978777682503576674561938704856601 : Int) * 97949780433508304960567109672690025000000 * 3917991217340332198422684386907601 := rfl
  have hBridge21 : ((q11EdgeS001G010082F01U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = N3.frac (1492546620978777682503576674561938704856601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G010082F01LogArgument = N3.frac (1492546620978777682503576674561938704856601) (97949780433508304960567109672690025000000) := rfl
  have hInt23 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1492546620978777682503576674561938704856601 : Int) * 97949780433508304960567109672690025000000 = (1492546620978777682503576674561938704856601 : Int) * 97949780433508304960567109672690025000000 := rfl
  have hBridge26 : ((q11EdgeS001G010082F01U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = q11EdgeS001G010082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G010082F01AtanArgument_exact : q11EdgeS001G010082F01U / q11EdgeS001G010082Y = q11EdgeS001G010082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G010082F01U = N3.frac (1221383456160815922949) (312969296311169005000) := rfl
  have hBridge2 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5546436677500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1221383456160815922949 : Int) * 62593859262233801 * (27732183387500000000 : Int) = (1221383456160815922949 : Int) * 312969296311169005000 * (5546436677500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G010082F01U / q11EdgeS001G010082Y) = N3.frac (1221383456160815922949) (27732183387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G010082F01AtanArgument = N3.frac (1221383456160815922949) (27732183387500000000) := rfl
  have hInt10 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1221383456160815922949 : Int) * 27732183387500000000 = (1221383456160815922949 : Int) * 27732183387500000000 := rfl
  have hBridge13 : (q11EdgeS001G010082F01U / q11EdgeS001G010082Y) = q11EdgeS001G010082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G010082F01LogK : Int := 4
def q11EdgeS001G010082F01LogDown : Rat := ((1047138874061 : Rat) / 1099511627776)
def q11EdgeS001G010082F01LogUp : Rat := ((523569437031 : Rat) / 549755813888)
def q11EdgeS001G010082F01LogY : Rat := ((-52372753715 : Rat) / 2146650501837)
theorem q11EdgeS001G010082F01LogK_exact : logRed q11EdgeS001G010082F01LogArgument = q11EdgeS001G010082F01LogK := by
  have hBridge1 : q11EdgeS001G010082F01LogArgument = N3.frac (1492546620978777682503576674561938704856601) (97949780433508304960567109672690025000000) := rfl
  have hInt2 : (97949780433508304960567109672690025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-47479052842298996263751437652404062296599 : Int) * 1492546620978777682503576674561938704856601 + (723479925870294357723693214490782600125801 : Int) * 97949780433508304960567109672690025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G010082F01LogArgument.num = (1492546620978777682503576674561938704856601 : Int) ∧ q11EdgeS001G010082F01LogArgument.den = (97949780433508304960567109672690025000000 : Nat) := N3.canonical hInt2 (-47479052842298996263751437652404062296599) (723479925870294357723693214490782600125801) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1492546620978777682503576674561938704856601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1492546620978777682503576674561938704856601 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1492546620978777682503576674561938704856601 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97949780433508304960567109672690025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97949780433508304960567109672690025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97949780433508304960567109672690025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1567196486936132879369073754763040400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1492546620978777682503576674561938704856601 : Int) * 1 * (1567196486936132879369073754763040400000000 : Int) = (1492546620978777682503576674561938704856601 : Int) * 97949780433508304960567109672690025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G010082F01LogArgument / pow2z (4 : Int)) = N3.frac (1492546620978777682503576674561938704856601) (1567196486936132879369073754763040400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1567196486936132879369073754763040400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1567196486936132879369073754763040399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1492546620978777682503576674561938704856601 : Int) * 3 ≤ (4 : Int) * 1567196486936132879369073754763040400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1791146084808198469965564995366345485430197 rfl
  have hBridge42 : (q11EdgeS001G010082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1567196486936132879369073754763040400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1567196486936132879369073754763040399999999 rfl
  have hInt45 : (2 : Int) * 1567196486936132879369073754763040400000000 ≤ (1492546620978777682503576674561938704856601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1343246889064067288772582514159735314569803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G010082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G010082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G010082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1492546620978777682503576674561938704856601 : Int) - (Nat.log2 97949780433508304960567109672690025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G010082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G010082F01LogDown_exact : rdn (q11EdgeS001G010082F01LogArgument / pow2z q11EdgeS001G010082F01LogK) = q11EdgeS001G010082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G010082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G010082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F01LogArgument = N3.frac (1492546620978777682503576674561938704856601) (97949780433508304960567109672690025000000) := rfl
  have hInt10 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1567196486936132879369073754763040400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1492546620978777682503576674561938704856601 : Int) * 1 * (1567196486936132879369073754763040400000000 : Int) = (1492546620978777682503576674561938704856601 : Int) * 97949780433508304960567109672690025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F01LogArgument / pow2z q11EdgeS001G010082F01LogK) = N3.frac (1492546620978777682503576674561938704856601) (1567196486936132879369073754763040400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1567196486936132879369073754763040400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1047138874061 : Int) * 1567196486936132879369073754763040400000000 ≤ (1492546620978777682503576674561938704856601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1287481120314676762586476798163537768549376 rfl
  have hInt18 : (1492546620978777682503576674561938704856601 : Int) * 1099511627776 < ((1047138874061 : Int)+1) * 1567196486936132879369073754763040400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279715366621456116782596956599502631450623 rfl
  have hBridge19 : (rdn (q11EdgeS001G010082F01LogArgument / pow2z q11EdgeS001G010082F01LogK)) = N3.frac (1047138874061) 1099511627776 := root129_rdn_cert (1047138874061 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082F01LogDown = N3.frac (1047138874061) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047138874061 : Int) * 1099511627776 = (1047138874061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G010082F01LogArgument / pow2z q11EdgeS001G010082F01LogK)) = q11EdgeS001G010082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082F01LogUp_exact : rup (q11EdgeS001G010082F01LogArgument / pow2z q11EdgeS001G010082F01LogK) = q11EdgeS001G010082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G010082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G010082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F01LogArgument = N3.frac (1492546620978777682503576674561938704856601) (97949780433508304960567109672690025000000) := rfl
  have hInt10 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1567196486936132879369073754763040400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1492546620978777682503576674561938704856601 : Int) * 1 * (1567196486936132879369073754763040400000000 : Int) = (1492546620978777682503576674561938704856601 : Int) * 97949780433508304960567109672690025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F01LogArgument / pow2z q11EdgeS001G010082F01LogK) = N3.frac (1492546620978777682503576674561938704856601) (1567196486936132879369073754763040400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1567196486936132879369073754763040400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1047138874062 : Int)-1) * 1567196486936132879369073754763040400000000 < (1492546620978777682503576674561938704856601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287481120314676762586476798163537768549375 rfl
  have hInt18 : (1492546620978777682503576674561938704856601 : Int) * 1099511627776 ≤ (1047138874062 : Int) * 1567196486936132879369073754763040400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 279715366621456116782596956599502631450624 rfl
  have hBridge19 : (rup (q11EdgeS001G010082F01LogArgument / pow2z q11EdgeS001G010082F01LogK)) = N3.frac (1047138874062) 1099511627776 := root129_rup_cert (1047138874062 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082F01LogUp = N3.frac (523569437031) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047138874062 : Int) * 549755813888 = (523569437031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G010082F01LogArgument / pow2z q11EdgeS001G010082F01LogK)) = q11EdgeS001G010082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082F01LogY_exact : logCoordinate q11EdgeS001G010082F01LogDown = q11EdgeS001G010082F01LogY := by
  have hBridge1 : q11EdgeS001G010082F01LogDown = N3.frac (1047138874061) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1047138874061 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-52372753715 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G010082F01LogDown - (1 : Rat)) = N3.frac (-52372753715) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1047138874061 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2146650501837 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G010082F01LogDown + (1 : Rat)) = N3.frac (2146650501837) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-52372753715 : Int) * 1099511627776 * (2146650501837 : Int) = (-52372753715 : Int) * 1099511627776 * (2146650501837 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G010082F01LogDown - (1 : Rat)) / (q11EdgeS001G010082F01LogDown + (1 : Rat))) = N3.frac (-52372753715) (2146650501837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G010082F01LogDown = ((q11EdgeS001G010082F01LogDown - (1 : Rat)) / (q11EdgeS001G010082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G010082F01LogDown = N3.frac (-52372753715) (2146650501837) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G010082F01LogY = N3.frac (-52372753715) (2146650501837) := rfl
  have hInt23 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-52372753715 : Int) * 2146650501837 = (-52372753715 : Int) * 2146650501837 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G010082F01LogDown = q11EdgeS001G010082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G010082F01LogH0 : Rat := ((53341974169121738804902290937644589716018893548555322222947532506037213494681905233486937539653179690369377040342005825301716 : Rat) / 53331388826604555014185984341421381131409643876930189470785267353644026651614369971475416540029414734038648057311347245498791)
def q11EdgeS001G010082F01LogH1 : Rat := ((3859171658197147324170230527606266309875852865244527281109564088386455298407572581246055183806450533 : Rat) / 11573379891055420682778245228011712388627774486714830668287026598190521404688523653213070630673327439)
def q11EdgeS001G010082F01LogH2 : Rat := ((2512593421923676751430462824966376065993970642725206222703169442432257069856 : Rat) / 12557625541889879792224186376775410274287297968846291846161922457252161291155)
def q11EdgeS001G010082F01LogH3 : Rat := ((77896494155835164136100243762887375098503794233357 : Rat) / 545023012239320463898168404075752515997109896351199)
def q11EdgeS001G010082F01LogH4 : Rat := ((1878291788718248583734492 : Rat) / 16896397382469161114706753)
def q11EdgeS001G010082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082F01LogP1 : Rat := ((2742905331692046301225 : Rat) / 4608108377037043940374569)
def q11EdgeS001G010082F01LogP2 : Rat := ((7523529658624654539336696743989203436500625 : Rat) / 21234662814518979112915652106847500623264021935761)
def q11EdgeS001G010082F01LogP3 : Rat := ((20636329613784805936387753797559695559008313286896191688650765625 : Rat) / 97851627599141920458889763974873326812628295861139936463599395770796062009)
def q11EdgeS001G010082F01LogP4 : Rat := ((56603498524204810869798124495823551392528062330694458565620608948713396036545625390625 : Rat) / 450910904846315091536814749143313469686796408573305090972221815513916418364487934540768985610649121)
def q11EdgeS001G010082F01LogP5 : Rat := ((155258037894464250060686708070190573469694452435404858969772734444834040949344508158374244899411477041015625 : Rat) / 2077846317919657987565687701613820044080895215984293096264361065726390648764196232654886358702444729897609664570571970603849)
def q11EdgeS001G010082F01LogP6 : Rat := ((425858099928771757740689516244058164259468824576761581250316427052606601281630904231141763086965031830325898332345745898681640625 : Rat) / 9574941023801152800584940888341273018121494840025962314937615668082880234776507289006273157827412279868577416504272084011784473636338318582173116081)
theorem q11EdgeS001G010082F01LogH6_exact : hsum (q11EdgeS001G010082F01LogY ^ 2) 6 0 = q11EdgeS001G010082F01LogH6 := by
  have hBridge1 : q11EdgeS001G010082F01LogY = N3.frac (-52372753715) (2146650501837) := rfl
  have hInt2 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52372753715 : Int) * (-52372753715 : Int) * (4608108377037043940374569 : Int) = (2742905331692046301225 : Int) * 2146650501837 * 2146650501837 := rfl
  have hBridge6 : (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) = N3.frac (2742905331692046301225) (4608108377037043940374569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F01LogY ^ 2) = (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) := pow_two q11EdgeS001G010082F01LogY
  have hBridge8 : (q11EdgeS001G010082F01LogY ^ 2) = N3.frac (2742905331692046301225) (4608108377037043940374569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G010082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G010082F01LogH5_exact : hsum (q11EdgeS001G010082F01LogY ^ 2) 5 1 = q11EdgeS001G010082F01LogH5 := by
  have hBridge1 : q11EdgeS001G010082F01LogY = N3.frac (-52372753715) (2146650501837) := rfl
  have hInt2 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52372753715 : Int) * (-52372753715 : Int) * (4608108377037043940374569 : Int) = (2742905331692046301225 : Int) * 2146650501837 * 2146650501837 := rfl
  have hBridge6 : (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) = N3.frac (2742905331692046301225) (4608108377037043940374569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F01LogY ^ 2) = (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) := pow_two q11EdgeS001G010082F01LogY
  have hBridge8 : (q11EdgeS001G010082F01LogY ^ 2) = N3.frac (2742905331692046301225) (4608108377037043940374569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2742905331692046301225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4608108377037043940374569 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G010082F01LogY ^ 2) * q11EdgeS001G010082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082F01LogY ^ 2) * q11EdgeS001G010082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082F01LogY ^ 2) * q11EdgeS001G010082F01LogH6)) = q11EdgeS001G010082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F01LogY ^ 2) 5 0 q11EdgeS001G010082F01LogH6 q11EdgeS001G010082F01LogH5 q11EdgeS001G010082F01LogH6_exact hBridge32
theorem q11EdgeS001G010082F01LogH4_exact : hsum (q11EdgeS001G010082F01LogY ^ 2) 4 2 = q11EdgeS001G010082F01LogH4 := by
  have hBridge1 : q11EdgeS001G010082F01LogY = N3.frac (-52372753715) (2146650501837) := rfl
  have hInt2 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52372753715 : Int) * (-52372753715 : Int) * (4608108377037043940374569 : Int) = (2742905331692046301225 : Int) * 2146650501837 * 2146650501837 := rfl
  have hBridge6 : (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) = N3.frac (2742905331692046301225) (4608108377037043940374569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F01LogY ^ 2) = (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) := pow_two q11EdgeS001G010082F01LogY
  have hBridge8 : (q11EdgeS001G010082F01LogY ^ 2) = N3.frac (2742905331692046301225) (4608108377037043940374569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F01LogH4 = N3.frac (1878291788718248583734492) (16896397382469161114706753) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50689192147407483344120259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2742905331692046301225 : Int) * (1 : Int) * (50689192147407483344120259 : Int) = (2742905331692046301225 : Int) * 4608108377037043940374569 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G010082F01LogY ^ 2) * q11EdgeS001G010082F01LogH5) = N3.frac (2742905331692046301225) (50689192147407483344120259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50689192147407483344120259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16896397382469161114706753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50689192147407483344120259 + (2742905331692046301225 : Int) * 9) * (16896397382469161114706753 : Int) = (1878291788718248583734492 : Int) * 9 * 50689192147407483344120259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082F01LogY ^ 2) * q11EdgeS001G010082F01LogH5)) = N3.frac (1878291788718248583734492) (16896397382469161114706753) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16896397382469161114706753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16896397382469161114706753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1878291788718248583734492 : Int) * 16896397382469161114706753 = (1878291788718248583734492 : Int) * 16896397382469161114706753 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082F01LogY ^ 2) * q11EdgeS001G010082F01LogH5)) = q11EdgeS001G010082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F01LogY ^ 2) 4 1 q11EdgeS001G010082F01LogH5 q11EdgeS001G010082F01LogH4 q11EdgeS001G010082F01LogH5_exact hBridge32
theorem q11EdgeS001G010082F01LogH3_exact : hsum (q11EdgeS001G010082F01LogY ^ 2) 3 3 = q11EdgeS001G010082F01LogH3 := by
  have hBridge1 : q11EdgeS001G010082F01LogY = N3.frac (-52372753715) (2146650501837) := rfl
  have hInt2 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52372753715 : Int) * (-52372753715 : Int) * (4608108377037043940374569 : Int) = (2742905331692046301225 : Int) * 2146650501837 * 2146650501837 := rfl
  have hBridge6 : (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) = N3.frac (2742905331692046301225) (4608108377037043940374569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F01LogY ^ 2) = (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) := pow_two q11EdgeS001G010082F01LogY
  have hBridge8 : (q11EdgeS001G010082F01LogY ^ 2) = N3.frac (2742905331692046301225) (4608108377037043940374569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F01LogH3 = N3.frac (77896494155835164136100243762887375098503794233357) (545023012239320463898168404075752515997109896351199) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F01LogH4 = N3.frac (1878291788718248583734492) (16896397382469161114706753) := rfl
  have hInt19 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16896397382469161114706753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77860430319902923414024057725107502285301413764457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2742905331692046301225 : Int) * (1878291788718248583734492 : Int) * (77860430319902923414024057725107502285301413764457 : Int) = (5151976561748674582312291111410401886054352700 : Int) * 4608108377037043940374569 * 16896397382469161114706753 := rfl
  have hBridge23 : ((q11EdgeS001G010082F01LogY ^ 2) * q11EdgeS001G010082F01LogH4) = N3.frac (5151976561748674582312291111410401886054352700) (77860430319902923414024057725107502285301413764457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77860430319902923414024057725107502285301413764457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (545023012239320463898168404075752515997109896351199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77860430319902923414024057725107502285301413764457 + (5151976561748674582312291111410401886054352700 : Int) * 7) * (545023012239320463898168404075752515997109896351199 : Int) = (77896494155835164136100243762887375098503794233357 : Int) * 7 * 77860430319902923414024057725107502285301413764457 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082F01LogY ^ 2) * q11EdgeS001G010082F01LogH4)) = N3.frac (77896494155835164136100243762887375098503794233357) (545023012239320463898168404075752515997109896351199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (545023012239320463898168404075752515997109896351199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (545023012239320463898168404075752515997109896351199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77896494155835164136100243762887375098503794233357 : Int) * 545023012239320463898168404075752515997109896351199 = (77896494155835164136100243762887375098503794233357 : Int) * 545023012239320463898168404075752515997109896351199 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082F01LogY ^ 2) * q11EdgeS001G010082F01LogH4)) = q11EdgeS001G010082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F01LogY ^ 2) 3 2 q11EdgeS001G010082F01LogH4 q11EdgeS001G010082F01LogH3 q11EdgeS001G010082F01LogH4_exact hBridge32
theorem q11EdgeS001G010082F01LogH2_exact : hsum (q11EdgeS001G010082F01LogY ^ 2) 2 4 = q11EdgeS001G010082F01LogH2 := by
  have hBridge1 : q11EdgeS001G010082F01LogY = N3.frac (-52372753715) (2146650501837) := rfl
  have hInt2 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52372753715 : Int) * (-52372753715 : Int) * (4608108377037043940374569 : Int) = (2742905331692046301225 : Int) * 2146650501837 * 2146650501837 := rfl
  have hBridge6 : (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) = N3.frac (2742905331692046301225) (4608108377037043940374569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F01LogY ^ 2) = (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) := pow_two q11EdgeS001G010082F01LogY
  have hBridge8 : (q11EdgeS001G010082F01LogY ^ 2) = N3.frac (2742905331692046301225) (4608108377037043940374569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F01LogH2 = N3.frac (2512593421923676751430462824966376065993970642725206222703169442432257069856) (12557625541889879792224186376775410274287297968846291846161922457252161291155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F01LogH3 = N3.frac (77896494155835164136100243762887375098503794233357) (545023012239320463898168404075752515997109896351199) := rfl
  have hInt19 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (545023012239320463898168404075752515997109896351199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2511525108377975958444837275355082054857459593769258369232384491450432258231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2742905331692046301225 : Int) * (77896494155835164136100243762887375098503794233357 : Int) * (2511525108377975958444837275355082054857459593769258369232384491450432258231 : Int) = (213662709140158597125109922258802227302209791189570694156990196364962325 : Int) * 4608108377037043940374569 * 545023012239320463898168404075752515997109896351199 := rfl
  have hBridge23 : ((q11EdgeS001G010082F01LogY ^ 2) * q11EdgeS001G010082F01LogH3) = N3.frac (213662709140158597125109922258802227302209791189570694156990196364962325) (2511525108377975958444837275355082054857459593769258369232384491450432258231) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2511525108377975958444837275355082054857459593769258369232384491450432258231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12557625541889879792224186376775410274287297968846291846161922457252161291155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2511525108377975958444837275355082054857459593769258369232384491450432258231 + (213662709140158597125109922258802227302209791189570694156990196364962325 : Int) * 5) * (12557625541889879792224186376775410274287297968846291846161922457252161291155 : Int) = (2512593421923676751430462824966376065993970642725206222703169442432257069856 : Int) * 5 * 2511525108377975958444837275355082054857459593769258369232384491450432258231 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082F01LogY ^ 2) * q11EdgeS001G010082F01LogH3)) = N3.frac (2512593421923676751430462824966376065993970642725206222703169442432257069856) (12557625541889879792224186376775410274287297968846291846161922457252161291155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12557625541889879792224186376775410274287297968846291846161922457252161291155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12557625541889879792224186376775410274287297968846291846161922457252161291155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2512593421923676751430462824966376065993970642725206222703169442432257069856 : Int) * 12557625541889879792224186376775410274287297968846291846161922457252161291155 = (2512593421923676751430462824966376065993970642725206222703169442432257069856 : Int) * 12557625541889879792224186376775410274287297968846291846161922457252161291155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082F01LogY ^ 2) * q11EdgeS001G010082F01LogH3)) = q11EdgeS001G010082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F01LogY ^ 2) 2 3 q11EdgeS001G010082F01LogH3 q11EdgeS001G010082F01LogH2 q11EdgeS001G010082F01LogH3_exact hBridge32
theorem q11EdgeS001G010082F01LogH1_exact : hsum (q11EdgeS001G010082F01LogY ^ 2) 1 5 = q11EdgeS001G010082F01LogH1 := by
  have hBridge1 : q11EdgeS001G010082F01LogY = N3.frac (-52372753715) (2146650501837) := rfl
  have hInt2 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52372753715 : Int) * (-52372753715 : Int) * (4608108377037043940374569 : Int) = (2742905331692046301225 : Int) * 2146650501837 * 2146650501837 := rfl
  have hBridge6 : (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) = N3.frac (2742905331692046301225) (4608108377037043940374569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F01LogY ^ 2) = (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) := pow_two q11EdgeS001G010082F01LogY
  have hBridge8 : (q11EdgeS001G010082F01LogY ^ 2) = N3.frac (2742905331692046301225) (4608108377037043940374569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F01LogH1 = N3.frac (3859171658197147324170230527606266309875852865244527281109564088386455298407572581246055183806450533) (11573379891055420682778245228011712388627774486714830668287026598190521404688523653213070630673327439) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F01LogH2 = N3.frac (2512593421923676751430462824966376065993970642725206222703169442432257069856) (12557625541889879792224186376775410274287297968846291846161922457252161291155) := rfl
  have hInt19 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12557625541889879792224186376775410274287297968846291846161922457252161291155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11573379891055420682778245228011712388627774486714830668287026598190521404688523653213070630673327439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2742905331692046301225 : Int) * (2512593421923676751430462824966376065993970642725206222703169442432257069856 : Int) * (11573379891055420682778245228011712388627774486714830668287026598190521404688523653213070630673327439 : Int) = (1378361178673763244148784935695513666594703006250391680555222322948163511398030175031640248674720 : Int) * 4608108377037043940374569 * 12557625541889879792224186376775410274287297968846291846161922457252161291155 := rfl
  have hBridge23 : ((q11EdgeS001G010082F01LogY ^ 2) * q11EdgeS001G010082F01LogH2) = N3.frac (1378361178673763244148784935695513666594703006250391680555222322948163511398030175031640248674720) (11573379891055420682778245228011712388627774486714830668287026598190521404688523653213070630673327439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11573379891055420682778245228011712388627774486714830668287026598190521404688523653213070630673327439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11573379891055420682778245228011712388627774486714830668287026598190521404688523653213070630673327439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11573379891055420682778245228011712388627774486714830668287026598190521404688523653213070630673327439 + (1378361178673763244148784935695513666594703006250391680555222322948163511398030175031640248674720 : Int) * 3) * (11573379891055420682778245228011712388627774486714830668287026598190521404688523653213070630673327439 : Int) = (3859171658197147324170230527606266309875852865244527281109564088386455298407572581246055183806450533 : Int) * 3 * 11573379891055420682778245228011712388627774486714830668287026598190521404688523653213070630673327439 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082F01LogY ^ 2) * q11EdgeS001G010082F01LogH2)) = N3.frac (3859171658197147324170230527606266309875852865244527281109564088386455298407572581246055183806450533) (11573379891055420682778245228011712388627774486714830668287026598190521404688523653213070630673327439) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11573379891055420682778245228011712388627774486714830668287026598190521404688523653213070630673327439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11573379891055420682778245228011712388627774486714830668287026598190521404688523653213070630673327439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3859171658197147324170230527606266309875852865244527281109564088386455298407572581246055183806450533 : Int) * 11573379891055420682778245228011712388627774486714830668287026598190521404688523653213070630673327439 = (3859171658197147324170230527606266309875852865244527281109564088386455298407572581246055183806450533 : Int) * 11573379891055420682778245228011712388627774486714830668287026598190521404688523653213070630673327439 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082F01LogY ^ 2) * q11EdgeS001G010082F01LogH2)) = q11EdgeS001G010082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F01LogY ^ 2) 1 4 q11EdgeS001G010082F01LogH2 q11EdgeS001G010082F01LogH1 q11EdgeS001G010082F01LogH2_exact hBridge32
theorem q11EdgeS001G010082F01LogH0_exact : hsum (q11EdgeS001G010082F01LogY ^ 2) 0 6 = q11EdgeS001G010082F01LogH0 := by
  have hBridge1 : q11EdgeS001G010082F01LogY = N3.frac (-52372753715) (2146650501837) := rfl
  have hInt2 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52372753715 : Int) * (-52372753715 : Int) * (4608108377037043940374569 : Int) = (2742905331692046301225 : Int) * 2146650501837 * 2146650501837 := rfl
  have hBridge6 : (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) = N3.frac (2742905331692046301225) (4608108377037043940374569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F01LogY ^ 2) = (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) := pow_two q11EdgeS001G010082F01LogY
  have hBridge8 : (q11EdgeS001G010082F01LogY ^ 2) = N3.frac (2742905331692046301225) (4608108377037043940374569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F01LogH0 = N3.frac (53341974169121738804902290937644589716018893548555322222947532506037213494681905233486937539653179690369377040342005825301716) (53331388826604555014185984341421381131409643876930189470785267353644026651614369971475416540029414734038648057311347245498791) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F01LogH1 = N3.frac (3859171658197147324170230527606266309875852865244527281109564088386455298407572581246055183806450533) (11573379891055420682778245228011712388627774486714830668287026598190521404688523653213070630673327439) := rfl
  have hInt19 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11573379891055420682778245228011712388627774486714830668287026598190521404688523653213070630673327439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53331388826604555014185984341421381131409643876930189470785267353644026651614369971475416540029414734038648057311347245498791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2742905331692046301225 : Int) * (3859171658197147324170230527606266309875852865244527281109564088386455298407572581246055183806450533 : Int) * (53331388826604555014185984341421381131409643876930189470785267353644026651614369971475416540029414734038648057311347245498791 : Int) = (10585342517183790716306596223208584609249671625132752162265152393186843067535262011520999623764956330728983030658579802925 : Int) * 4608108377037043940374569 * 11573379891055420682778245228011712388627774486714830668287026598190521404688523653213070630673327439 := rfl
  have hBridge23 : ((q11EdgeS001G010082F01LogY ^ 2) * q11EdgeS001G010082F01LogH1) = N3.frac (10585342517183790716306596223208584609249671625132752162265152393186843067535262011520999623764956330728983030658579802925) (53331388826604555014185984341421381131409643876930189470785267353644026651614369971475416540029414734038648057311347245498791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53331388826604555014185984341421381131409643876930189470785267353644026651614369971475416540029414734038648057311347245498791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53331388826604555014185984341421381131409643876930189470785267353644026651614369971475416540029414734038648057311347245498791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53331388826604555014185984341421381131409643876930189470785267353644026651614369971475416540029414734038648057311347245498791 + (10585342517183790716306596223208584609249671625132752162265152393186843067535262011520999623764956330728983030658579802925 : Int) * 1) * (53331388826604555014185984341421381131409643876930189470785267353644026651614369971475416540029414734038648057311347245498791 : Int) = (53341974169121738804902290937644589716018893548555322222947532506037213494681905233486937539653179690369377040342005825301716 : Int) * 1 * 53331388826604555014185984341421381131409643876930189470785267353644026651614369971475416540029414734038648057311347245498791 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082F01LogY ^ 2) * q11EdgeS001G010082F01LogH1)) = N3.frac (53341974169121738804902290937644589716018893548555322222947532506037213494681905233486937539653179690369377040342005825301716) (53331388826604555014185984341421381131409643876930189470785267353644026651614369971475416540029414734038648057311347245498791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53331388826604555014185984341421381131409643876930189470785267353644026651614369971475416540029414734038648057311347245498791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53331388826604555014185984341421381131409643876930189470785267353644026651614369971475416540029414734038648057311347245498791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53341974169121738804902290937644589716018893548555322222947532506037213494681905233486937539653179690369377040342005825301716 : Int) * 53331388826604555014185984341421381131409643876930189470785267353644026651614369971475416540029414734038648057311347245498791 = (53341974169121738804902290937644589716018893548555322222947532506037213494681905233486937539653179690369377040342005825301716 : Int) * 53331388826604555014185984341421381131409643876930189470785267353644026651614369971475416540029414734038648057311347245498791 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082F01LogY ^ 2) * q11EdgeS001G010082F01LogH1)) = q11EdgeS001G010082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F01LogY ^ 2) 0 5 q11EdgeS001G010082F01LogH1 q11EdgeS001G010082F01LogH0 q11EdgeS001G010082F01LogH1_exact hBridge32
theorem q11EdgeS001G010082F01LogP0_exact : (q11EdgeS001G010082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G010082F01LogP0 := by
  have hBridge1 : q11EdgeS001G010082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G010082F01LogP1_exact : (q11EdgeS001G010082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G010082F01LogP1 := by
  have hBridge1 : q11EdgeS001G010082F01LogP1 = N3.frac (2742905331692046301225) (4608108377037043940374569) := rfl
  have hBridge2 : q11EdgeS001G010082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082F01LogY = N3.frac (-52372753715) (2146650501837) := rfl
  have hInt4 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52372753715 : Int) * (-52372753715 : Int) * (4608108377037043940374569 : Int) = (2742905331692046301225 : Int) * 2146650501837 * 2146650501837 := rfl
  have hBridge8 : (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) = N3.frac (2742905331692046301225) (4608108377037043940374569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F01LogY ^ 2) = (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) := pow_two q11EdgeS001G010082F01LogY
  have hBridge10 : (q11EdgeS001G010082F01LogY ^ 2) = N3.frac (2742905331692046301225) (4608108377037043940374569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2742905331692046301225 : Int) * (4608108377037043940374569 : Int) = (2742905331692046301225 : Int) * 1 * 4608108377037043940374569 := rfl
  have hBridge15 : (q11EdgeS001G010082F01LogP0 * (q11EdgeS001G010082F01LogY ^ 2)) = N3.frac (2742905331692046301225) (4608108377037043940374569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2742905331692046301225 : Int) * 4608108377037043940374569 = (2742905331692046301225 : Int) * 4608108377037043940374569 := rfl
  have hBridge19 : (q11EdgeS001G010082F01LogP0 * (q11EdgeS001G010082F01LogY ^ 2)) = q11EdgeS001G010082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F01LogY ^ 2) 0 q11EdgeS001G010082F01LogP0 q11EdgeS001G010082F01LogP1 q11EdgeS001G010082F01LogP0_exact hBridge19
theorem q11EdgeS001G010082F01LogP2_exact : (q11EdgeS001G010082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G010082F01LogP2 := by
  have hBridge1 : q11EdgeS001G010082F01LogP2 = N3.frac (7523529658624654539336696743989203436500625) (21234662814518979112915652106847500623264021935761) := rfl
  have hBridge2 : q11EdgeS001G010082F01LogP1 = N3.frac (2742905331692046301225) (4608108377037043940374569) := rfl
  have hBridge3 : q11EdgeS001G010082F01LogY = N3.frac (-52372753715) (2146650501837) := rfl
  have hInt4 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52372753715 : Int) * (-52372753715 : Int) * (4608108377037043940374569 : Int) = (2742905331692046301225 : Int) * 2146650501837 * 2146650501837 := rfl
  have hBridge8 : (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) = N3.frac (2742905331692046301225) (4608108377037043940374569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F01LogY ^ 2) = (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) := pow_two q11EdgeS001G010082F01LogY
  have hBridge10 : (q11EdgeS001G010082F01LogY ^ 2) = N3.frac (2742905331692046301225) (4608108377037043940374569) := hBridge9.trans hBridge8
  have hInt11 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21234662814518979112915652106847500623264021935761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2742905331692046301225 : Int) * (2742905331692046301225 : Int) * (21234662814518979112915652106847500623264021935761 : Int) = (7523529658624654539336696743989203436500625 : Int) * 4608108377037043940374569 * 4608108377037043940374569 := rfl
  have hBridge15 : (q11EdgeS001G010082F01LogP1 * (q11EdgeS001G010082F01LogY ^ 2)) = N3.frac (7523529658624654539336696743989203436500625) (21234662814518979112915652106847500623264021935761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21234662814518979112915652106847500623264021935761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21234662814518979112915652106847500623264021935761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7523529658624654539336696743989203436500625 : Int) * 21234662814518979112915652106847500623264021935761 = (7523529658624654539336696743989203436500625 : Int) * 21234662814518979112915652106847500623264021935761 := rfl
  have hBridge19 : (q11EdgeS001G010082F01LogP1 * (q11EdgeS001G010082F01LogY ^ 2)) = q11EdgeS001G010082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F01LogY ^ 2) 1 q11EdgeS001G010082F01LogP1 q11EdgeS001G010082F01LogP2 q11EdgeS001G010082F01LogP1_exact hBridge19
theorem q11EdgeS001G010082F01LogP3_exact : (q11EdgeS001G010082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G010082F01LogP3 := by
  have hBridge1 : q11EdgeS001G010082F01LogP3 = N3.frac (20636329613784805936387753797559695559008313286896191688650765625) (97851627599141920458889763974873326812628295861139936463599395770796062009) := rfl
  have hBridge2 : q11EdgeS001G010082F01LogP2 = N3.frac (7523529658624654539336696743989203436500625) (21234662814518979112915652106847500623264021935761) := rfl
  have hBridge3 : q11EdgeS001G010082F01LogY = N3.frac (-52372753715) (2146650501837) := rfl
  have hInt4 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52372753715 : Int) * (-52372753715 : Int) * (4608108377037043940374569 : Int) = (2742905331692046301225 : Int) * 2146650501837 * 2146650501837 := rfl
  have hBridge8 : (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) = N3.frac (2742905331692046301225) (4608108377037043940374569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F01LogY ^ 2) = (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) := pow_two q11EdgeS001G010082F01LogY
  have hBridge10 : (q11EdgeS001G010082F01LogY ^ 2) = N3.frac (2742905331692046301225) (4608108377037043940374569) := hBridge9.trans hBridge8
  have hInt11 : (21234662814518979112915652106847500623264021935761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97851627599141920458889763974873326812628295861139936463599395770796062009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7523529658624654539336696743989203436500625 : Int) * (2742905331692046301225 : Int) * (97851627599141920458889763974873326812628295861139936463599395770796062009 : Int) = (20636329613784805936387753797559695559008313286896191688650765625 : Int) * 21234662814518979112915652106847500623264021935761 * 4608108377037043940374569 := rfl
  have hBridge15 : (q11EdgeS001G010082F01LogP2 * (q11EdgeS001G010082F01LogY ^ 2)) = N3.frac (20636329613784805936387753797559695559008313286896191688650765625) (97851627599141920458889763974873326812628295861139936463599395770796062009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97851627599141920458889763974873326812628295861139936463599395770796062009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97851627599141920458889763974873326812628295861139936463599395770796062009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20636329613784805936387753797559695559008313286896191688650765625 : Int) * 97851627599141920458889763974873326812628295861139936463599395770796062009 = (20636329613784805936387753797559695559008313286896191688650765625 : Int) * 97851627599141920458889763974873326812628295861139936463599395770796062009 := rfl
  have hBridge19 : (q11EdgeS001G010082F01LogP2 * (q11EdgeS001G010082F01LogY ^ 2)) = q11EdgeS001G010082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F01LogY ^ 2) 2 q11EdgeS001G010082F01LogP2 q11EdgeS001G010082F01LogP3 q11EdgeS001G010082F01LogP2_exact hBridge19
theorem q11EdgeS001G010082F01LogP4_exact : (q11EdgeS001G010082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G010082F01LogP4 := by
  have hBridge1 : q11EdgeS001G010082F01LogP4 = N3.frac (56603498524204810869798124495823551392528062330694458565620608948713396036545625390625) (450910904846315091536814749143313469686796408573305090972221815513916418364487934540768985610649121) := rfl
  have hBridge2 : q11EdgeS001G010082F01LogP3 = N3.frac (20636329613784805936387753797559695559008313286896191688650765625) (97851627599141920458889763974873326812628295861139936463599395770796062009) := rfl
  have hBridge3 : q11EdgeS001G010082F01LogY = N3.frac (-52372753715) (2146650501837) := rfl
  have hInt4 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52372753715 : Int) * (-52372753715 : Int) * (4608108377037043940374569 : Int) = (2742905331692046301225 : Int) * 2146650501837 * 2146650501837 := rfl
  have hBridge8 : (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) = N3.frac (2742905331692046301225) (4608108377037043940374569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F01LogY ^ 2) = (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) := pow_two q11EdgeS001G010082F01LogY
  have hBridge10 : (q11EdgeS001G010082F01LogY ^ 2) = N3.frac (2742905331692046301225) (4608108377037043940374569) := hBridge9.trans hBridge8
  have hInt11 : (97851627599141920458889763974873326812628295861139936463599395770796062009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (450910904846315091536814749143313469686796408573305090972221815513916418364487934540768985610649121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20636329613784805936387753797559695559008313286896191688650765625 : Int) * (2742905331692046301225 : Int) * (450910904846315091536814749143313469686796408573305090972221815513916418364487934540768985610649121 : Int) = (56603498524204810869798124495823551392528062330694458565620608948713396036545625390625 : Int) * 97851627599141920458889763974873326812628295861139936463599395770796062009 * 4608108377037043940374569 := rfl
  have hBridge15 : (q11EdgeS001G010082F01LogP3 * (q11EdgeS001G010082F01LogY ^ 2)) = N3.frac (56603498524204810869798124495823551392528062330694458565620608948713396036545625390625) (450910904846315091536814749143313469686796408573305090972221815513916418364487934540768985610649121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (450910904846315091536814749143313469686796408573305090972221815513916418364487934540768985610649121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (450910904846315091536814749143313469686796408573305090972221815513916418364487934540768985610649121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56603498524204810869798124495823551392528062330694458565620608948713396036545625390625 : Int) * 450910904846315091536814749143313469686796408573305090972221815513916418364487934540768985610649121 = (56603498524204810869798124495823551392528062330694458565620608948713396036545625390625 : Int) * 450910904846315091536814749143313469686796408573305090972221815513916418364487934540768985610649121 := rfl
  have hBridge19 : (q11EdgeS001G010082F01LogP3 * (q11EdgeS001G010082F01LogY ^ 2)) = q11EdgeS001G010082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F01LogY ^ 2) 3 q11EdgeS001G010082F01LogP3 q11EdgeS001G010082F01LogP4 q11EdgeS001G010082F01LogP3_exact hBridge19
theorem q11EdgeS001G010082F01LogP5_exact : (q11EdgeS001G010082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G010082F01LogP5 := by
  have hBridge1 : q11EdgeS001G010082F01LogP5 = N3.frac (155258037894464250060686708070190573469694452435404858969772734444834040949344508158374244899411477041015625) (2077846317919657987565687701613820044080895215984293096264361065726390648764196232654886358702444729897609664570571970603849) := rfl
  have hBridge2 : q11EdgeS001G010082F01LogP4 = N3.frac (56603498524204810869798124495823551392528062330694458565620608948713396036545625390625) (450910904846315091536814749143313469686796408573305090972221815513916418364487934540768985610649121) := rfl
  have hBridge3 : q11EdgeS001G010082F01LogY = N3.frac (-52372753715) (2146650501837) := rfl
  have hInt4 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52372753715 : Int) * (-52372753715 : Int) * (4608108377037043940374569 : Int) = (2742905331692046301225 : Int) * 2146650501837 * 2146650501837 := rfl
  have hBridge8 : (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) = N3.frac (2742905331692046301225) (4608108377037043940374569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F01LogY ^ 2) = (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) := pow_two q11EdgeS001G010082F01LogY
  have hBridge10 : (q11EdgeS001G010082F01LogY ^ 2) = N3.frac (2742905331692046301225) (4608108377037043940374569) := hBridge9.trans hBridge8
  have hInt11 : (450910904846315091536814749143313469686796408573305090972221815513916418364487934540768985610649121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2077846317919657987565687701613820044080895215984293096264361065726390648764196232654886358702444729897609664570571970603849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56603498524204810869798124495823551392528062330694458565620608948713396036545625390625 : Int) * (2742905331692046301225 : Int) * (2077846317919657987565687701613820044080895215984293096264361065726390648764196232654886358702444729897609664570571970603849 : Int) = (155258037894464250060686708070190573469694452435404858969772734444834040949344508158374244899411477041015625 : Int) * 450910904846315091536814749143313469686796408573305090972221815513916418364487934540768985610649121 * 4608108377037043940374569 := rfl
  have hBridge15 : (q11EdgeS001G010082F01LogP4 * (q11EdgeS001G010082F01LogY ^ 2)) = N3.frac (155258037894464250060686708070190573469694452435404858969772734444834040949344508158374244899411477041015625) (2077846317919657987565687701613820044080895215984293096264361065726390648764196232654886358702444729897609664570571970603849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2077846317919657987565687701613820044080895215984293096264361065726390648764196232654886358702444729897609664570571970603849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2077846317919657987565687701613820044080895215984293096264361065726390648764196232654886358702444729897609664570571970603849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (155258037894464250060686708070190573469694452435404858969772734444834040949344508158374244899411477041015625 : Int) * 2077846317919657987565687701613820044080895215984293096264361065726390648764196232654886358702444729897609664570571970603849 = (155258037894464250060686708070190573469694452435404858969772734444834040949344508158374244899411477041015625 : Int) * 2077846317919657987565687701613820044080895215984293096264361065726390648764196232654886358702444729897609664570571970603849 := rfl
  have hBridge19 : (q11EdgeS001G010082F01LogP4 * (q11EdgeS001G010082F01LogY ^ 2)) = q11EdgeS001G010082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F01LogY ^ 2) 4 q11EdgeS001G010082F01LogP4 q11EdgeS001G010082F01LogP5 q11EdgeS001G010082F01LogP4_exact hBridge19
theorem q11EdgeS001G010082F01LogP6_exact : (q11EdgeS001G010082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G010082F01LogP6 := by
  have hBridge1 : q11EdgeS001G010082F01LogP6 = N3.frac (425858099928771757740689516244058164259468824576761581250316427052606601281630904231141763086965031830325898332345745898681640625) (9574941023801152800584940888341273018121494840025962314937615668082880234776507289006273157827412279868577416504272084011784473636338318582173116081) := rfl
  have hBridge2 : q11EdgeS001G010082F01LogP5 = N3.frac (155258037894464250060686708070190573469694452435404858969772734444834040949344508158374244899411477041015625) (2077846317919657987565687701613820044080895215984293096264361065726390648764196232654886358702444729897609664570571970603849) := rfl
  have hBridge3 : q11EdgeS001G010082F01LogY = N3.frac (-52372753715) (2146650501837) := rfl
  have hInt4 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52372753715 : Int) * (-52372753715 : Int) * (4608108377037043940374569 : Int) = (2742905331692046301225 : Int) * 2146650501837 * 2146650501837 := rfl
  have hBridge8 : (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) = N3.frac (2742905331692046301225) (4608108377037043940374569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F01LogY ^ 2) = (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) := pow_two q11EdgeS001G010082F01LogY
  have hBridge10 : (q11EdgeS001G010082F01LogY ^ 2) = N3.frac (2742905331692046301225) (4608108377037043940374569) := hBridge9.trans hBridge8
  have hInt11 : (2077846317919657987565687701613820044080895215984293096264361065726390648764196232654886358702444729897609664570571970603849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9574941023801152800584940888341273018121494840025962314937615668082880234776507289006273157827412279868577416504272084011784473636338318582173116081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (155258037894464250060686708070190573469694452435404858969772734444834040949344508158374244899411477041015625 : Int) * (2742905331692046301225 : Int) * (9574941023801152800584940888341273018121494840025962314937615668082880234776507289006273157827412279868577416504272084011784473636338318582173116081 : Int) = (425858099928771757740689516244058164259468824576761581250316427052606601281630904231141763086965031830325898332345745898681640625 : Int) * 2077846317919657987565687701613820044080895215984293096264361065726390648764196232654886358702444729897609664570571970603849 * 4608108377037043940374569 := rfl
  have hBridge15 : (q11EdgeS001G010082F01LogP5 * (q11EdgeS001G010082F01LogY ^ 2)) = N3.frac (425858099928771757740689516244058164259468824576761581250316427052606601281630904231141763086965031830325898332345745898681640625) (9574941023801152800584940888341273018121494840025962314937615668082880234776507289006273157827412279868577416504272084011784473636338318582173116081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9574941023801152800584940888341273018121494840025962314937615668082880234776507289006273157827412279868577416504272084011784473636338318582173116081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9574941023801152800584940888341273018121494840025962314937615668082880234776507289006273157827412279868577416504272084011784473636338318582173116081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (425858099928771757740689516244058164259468824576761581250316427052606601281630904231141763086965031830325898332345745898681640625 : Int) * 9574941023801152800584940888341273018121494840025962314937615668082880234776507289006273157827412279868577416504272084011784473636338318582173116081 = (425858099928771757740689516244058164259468824576761581250316427052606601281630904231141763086965031830325898332345745898681640625 : Int) * 9574941023801152800584940888341273018121494840025962314937615668082880234776507289006273157827412279868577416504272084011784473636338318582173116081 := rfl
  have hBridge19 : (q11EdgeS001G010082F01LogP5 * (q11EdgeS001G010082F01LogY ^ 2)) = q11EdgeS001G010082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F01LogY ^ 2) 5 q11EdgeS001G010082F01LogP5 q11EdgeS001G010082F01LogP6 q11EdgeS001G010082F01LogP5_exact hBridge19
def q11EdgeS001G010082F01LogPositive : QI := ⟨((23397127939 : Rat) / 8589934592), ((1497416188097 : Rat) / 549755813888)⟩
theorem q11EdgeS001G010082F01LogPositive_exact : logPos q11EdgeS001G010082F01LogArgument q11EdgeS001G010082F01LogK = q11EdgeS001G010082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G010082F01LogArgument q11EdgeS001G010082F01LogK q11EdgeS001G010082F01LogDown q11EdgeS001G010082F01LogUp q11EdgeS001G010082F01LogY q11EdgeS001G010082F01LogH0 q11EdgeS001G010082F01LogP6 q11EdgeS001G010082F01LogPositive
    q11EdgeS001G010082F01LogDown_exact q11EdgeS001G010082F01LogUp_exact q11EdgeS001G010082F01LogY_exact q11EdgeS001G010082F01LogH0_exact q11EdgeS001G010082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F01LogDown = N3.frac (1047138874061) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G010082F01LogUp = N3.frac (523569437031) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G010082F01LogY = N3.frac (-52372753715) (2146650501837) := rfl
  have hBridge7 : q11EdgeS001G010082F01LogH0 = N3.frac (53341974169121738804902290937644589716018893548555322222947532506037213494681905233486937539653179690369377040342005825301716) (53331388826604555014185984341421381131409643876930189470785267353644026651614369971475416540029414734038648057311347245498791) := rfl
  have hBridge8 : q11EdgeS001G010082F01LogP6 = N3.frac (425858099928771757740689516244058164259468824576761581250316427052606601281630904231141763086965031830325898332345745898681640625) (9574941023801152800584940888341273018121494840025962314937615668082880234776507289006273157827412279868577416504272084011784473636338318582173116081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1047138874061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047138874060 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G010082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2146650501837 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2146650501836 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-52372753715 : Int) * 1 < (0 : Int) * 2146650501837 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52372753714 rfl
  have hBridge16 : q11EdgeS001G010082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G010082F01LogY) = N3.frac (52372753715) (2146650501837) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-52372753715) (2146650501837))
  have hInt18 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (53331388826604555014185984341421381131409643876930189470785267353644026651614369971475416540029414734038648057311347245498791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114483852588294842597952417940564031751622154871633645494476687615166162762345390065468286290962753337565465737980428701504547339526779067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-52372753715 : Int) * (53341974169121738804902290937644589716018893548555322222947532506037213494681905233486937539653179690369377040342005825301716 : Int) * (114483852588294842597952417940564031751622154871633645494476687615166162762345390065468286290962753337565465737980428701504547339526779067 : Int) = (-2793666075831304584281706117916536519399279302105290284834897441305643732981849885060380950433844026440355341111807490457622087634874940 : Int) * 2146650501837 * 53331388826604555014185984341421381131409643876930189470785267353644026651614369971475416540029414734038648057311347245498791 := rfl
  have hBridge22 : (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogH0) = N3.frac (-2793666075831304584281706117916536519399279302105290284834897441305643732981849885060380950433844026440355341111807490457622087634874940) (114483852588294842597952417940564031751622154871633645494476687615166162762345390065468286290962753337565465737980428701504547339526779067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (114483852588294842597952417940564031751622154871633645494476687615166162762345390065468286290962753337565465737980428701504547339526779067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (114483852588294842597952417940564031751622154871633645494476687615166162762345390065468286290962753337565465737980428701504547339526779067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2793666075831304584281706117916536519399279302105290284834897441305643732981849885060380950433844026440355341111807490457622087634874940 : Int) * (114483852588294842597952417940564031751622154871633645494476687615166162762345390065468286290962753337565465737980428701504547339526779067 : Int) = (-5587332151662609168563412235833073038798558604210580569669794882611287465963699770120761900867688052880710682223614980915244175269749880 : Int) * 1 * 114483852588294842597952417940564031751622154871633645494476687615166162762345390065468286290962753337565465737980428701504547339526779067 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogH0)) = N3.frac (-5587332151662609168563412235833073038798558604210580569669794882611287465963699770120761900867688052880710682223614980915244175269749880) (114483852588294842597952417940564031751622154871633645494476687615166162762345390065468286290962753337565465737980428701504547339526779067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9574941023801152800584940888341273018121494840025962314937615668082880234776507289006273157827412279868577416504272084011784473636338318582173116081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20554051953802423220674781345102774306869934493378338037469682915238348879691357751483404667291317275214978003546180635398286964553330547823534701957288704740797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52372753715 : Int) * (425858099928771757740689516244058164259468824576761581250316427052606601281630904231141763086965031830325898332345745898681640625 : Int) * (20554051953802423220674781345102774306869934493378338037469682915238348879691357751483404667291317275214978003546180635398286964553330547823534701957288704740797 : Int) = (22303361385107422310600776868532550068896176106279273407096783999844928877706058700830338991404497738866793941546072968179624907645263671875 : Int) * 2146650501837 * 9574941023801152800584940888341273018121494840025962314937615668082880234776507289006273157827412279868577416504272084011784473636338318582173116081 := rfl
  have hBridge32 : ((-q11EdgeS001G010082F01LogY) * q11EdgeS001G010082F01LogP6) = N3.frac (22303361385107422310600776868532550068896176106279273407096783999844928877706058700830338991404497738866793941546072968179624907645263671875) (20554051953802423220674781345102774306869934493378338037469682915238348879691357751483404667291317275214978003546180635398286964553330547823534701957288704740797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2146650501837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-52372753715 : Int) * (-52372753715 : Int) * (4608108377037043940374569 : Int) = (2742905331692046301225 : Int) * 2146650501837 * 2146650501837 := rfl
  have hBridge37 : (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) = N3.frac (2742905331692046301225) (4608108377037043940374569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G010082F01LogY ^ 2) = (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogY) := pow_two q11EdgeS001G010082F01LogY
  have hBridge39 : (q11EdgeS001G010082F01LogY ^ 2) = N3.frac (2742905331692046301225) (4608108377037043940374569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4608108377037043940374569 - (2742905331692046301225 : Int) * 1) * (4608108377037043940374569 : Int) = (4605365471705351894073344 : Int) * 1 * 4608108377037043940374569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G010082F01LogY ^ 2)) = N3.frac (4605365471705351894073344) (4608108377037043940374569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20554051953802423220674781345102774306869934493378338037469682915238348879691357751483404667291317275214978003546180635398286964553330547823534701957288704740797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4608108377037043940374569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20541817471867731784361971715281871592671258246109801864077016327580456291816446724251172010510291828148332035775049132613769326190889797658639730741490453839872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4605365471705351894073344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (22303361385107422310600776868532550068896176106279273407096783999844928877706058700830338991404497738866793941546072968179624907645263671875 : Int) * 4608108377037043940374569 * (20541817471867731784361971715281871592671258246109801864077016327580456291816446724251172010510291828148332035775049132613769326190889797658639730741490453839872 : Int) = (22303361385107422310600776868532550068896176106279273407096783999844928877706058700830338991404497738866793941546072968179624907645263671875 : Int) * 20554051953802423220674781345102774306869934493378338037469682915238348879691357751483404667291317275214978003546180635398286964553330547823534701957288704740797 * (4605365471705351894073344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G010082F01LogY) * q11EdgeS001G010082F01LogP6) / ((1 : Rat) - (q11EdgeS001G010082F01LogY ^ 2))) = N3.frac (22303361385107422310600776868532550068896176106279273407096783999844928877706058700830338991404497738866793941546072968179624907645263671875) (20541817471867731784361971715281871592671258246109801864077016327580456291816446724251172010510291828148332035775049132613769326190889797658639730741490453839872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20541817471867731784361971715281871592671258246109801864077016327580456291816446724251172010510291828148332035775049132613769326190889797658639730741490453839872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10270908735933865892180985857640935796335629123054900932038508163790228145908223362125586005255145914074166017887524566306884663095444898829319865370745226919936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (22303361385107422310600776868532550068896176106279273407096783999844928877706058700830338991404497738866793941546072968179624907645263671875 : Int) * (10270908735933865892180985857640935796335629123054900932038508163790228145908223362125586005255145914074166017887524566306884663095444898829319865370745226919936 : Int) = (22303361385107422310600776868532550068896176106279273407096783999844928877706058700830338991404497738866793941546072968179624907645263671875 : Int) * 1 * 20541817471867731784361971715281871592671258246109801864077016327580456291816446724251172010510291828148332035775049132613769326190889797658639730741490453839872 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G010082F01LogY) * q11EdgeS001G010082F01LogP6) / ((1 : Rat) - (q11EdgeS001G010082F01LogY ^ 2)))) = N3.frac (22303361385107422310600776868532550068896176106279273407096783999844928877706058700830338991404497738866793941546072968179624907645263671875) (10270908735933865892180985857640935796335629123054900932038508163790228145908223362125586005255145914074166017887524566306884663095444898829319865370745226919936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G010082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G010082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G010082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G010082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((523569437031 : Int) * 1099511627776 - (1047138874061 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G010082F01LogUp - q11EdgeS001G010082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1047138874061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1047138874061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1047138874061 : Int) = (1 : Int) * 1099511627776 * (1047138874061 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G010082F01LogUp - q11EdgeS001G010082F01LogDown) / q11EdgeS001G010082F01LogDown) = N3.frac (1) (1047138874061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (114483852588294842597952417940564031751622154871633645494476687615166162762345390065468286290962753337565465737980428701504547339526779067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10270908735933865892180985857640935796335629123054900932038508163790228145908223362125586005255145914074166017887524566306884663095444898829319865370745226919936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (112979996095272524813990844434050293759691920353603910252423589801692509604990456983381446057806605054815826196762770229375731294049893887122518519078197496119296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5587332151662609168563412235833073038798558604210580569669794882611287465963699770120761900867688052880710682223614980915244175269749880 : Int) * 10270908735933865892180985857640935796335629123054900932038508163790228145908223362125586005255145914074166017887524566306884663095444898829319865370745226919936 - (22303361385107422310600776868532550068896176106279273407096783999844928877706058700830338991404497738866793941546072968179624907645263671875 : Int) * 114483852588294842597952417940564031751622154871633645494476687615166162762345390065468286290962753337565465737980428701504547339526779067) * (112979996095272524813990844434050293759691920353603910252423589801692509604990456983381446057806605054815826196762770229375731294049893887122518519078197496119296 : Int) = (-5513937122189175176530066539565621783818895566235972909328219527016342980395397061817792673613494026375386921093587564176462870124191450753753128460224455076065 : Int) * 114483852588294842597952417940564031751622154871633645494476687615166162762345390065468286290962753337565465737980428701504547339526779067 * 10270908735933865892180985857640935796335629123054900932038508163790228145908223362125586005255145914074166017887524566306884663095444898829319865370745226919936 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082F01LogY) * q11EdgeS001G010082F01LogP6) / ((1 : Rat) - (q11EdgeS001G010082F01LogY ^ 2))))) = N3.frac (-5513937122189175176530066539565621783818895566235972909328219527016342980395397061817792673613494026375386921093587564176462870124191450753753128460224455076065) (112979996095272524813990844434050293759691920353603910252423589801692509604990456983381446057806605054815826196762770229375731294049893887122518519078197496119296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G010082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (112979996095272524813990844434050293759691920353603910252423589801692509604990456983381446057806605054815826196762770229375731294049893887122518519078197496119296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (53873060271869909674640104500794550781103096176912264944278521443220381548400143138590548542884161498458779428845772852599969527268359130440959224261378048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5513937122189175176530066539565621783818895566235972909328219527016342980395397061817792673613494026375386921093587564176462870124191450753753128460224455076065 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 112979996095272524813990844434050293759691920353603910252423589801692509604990456983381446057806605054815826196762770229375731294049893887122518519078197496119296) * (53873060271869909674640104500794550781103096176912264944278521443220381548400143138590548542884161498458779428845772852599969527268359130440959224261378048000000000000000000000 : Int) = (146738589234475110976532149216266947572663750381730263874248707069626354370845409165468852832372940086938672930046093879948519304678453038534529471478668564038636456620090208939 : Int) * 112979996095272524813990844434050293759691920353603910252423589801692509604990456983381446057806605054815826196762770229375731294049893887122518519078197496119296 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082F01LogY) * q11EdgeS001G010082F01LogP6) / ((1 : Rat) - (q11EdgeS001G010082F01LogY ^ 2))))) + ((q11EdgeS001G010082F01LogK : Rat) * L2.lo)) = N3.frac (146738589234475110976532149216266947572663750381730263874248707069626354370845409165468852832372940086938672930046093879948519304678453038534529471478668564038636456620090208939) (53873060271869909674640104500794550781103096176912264944278521443220381548400143138590548542884161498458779428845772852599969527268359130440959224261378048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (114483852588294842597952417940564031751622154871633645494476687615166162762345390065468286290962753337565465737980428701504547339526779067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10270908735933865892180985857640935796335629123054900932038508163790228145908223362125586005255145914074166017887524566306884663095444898829319865370745226919936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (112979996095272524813990844434050293759691920353603910252423589801692509604990456983381446057806605054815826196762770229375731294049893887122518519078197496119296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5587332151662609168563412235833073038798558604210580569669794882611287465963699770120761900867688052880710682223614980915244175269749880 : Int) * 10270908735933865892180985857640935796335629123054900932038508163790228145908223362125586005255145914074166017887524566306884663095444898829319865370745226919936 + (22303361385107422310600776868532550068896176106279273407096783999844928877706058700830338991404497738866793941546072968179624907645263671875 : Int) * 114483852588294842597952417940564031751622154871633645494476687615166162762345390065468286290962753337565465737980428701504547339526779067) * (112979996095272524813990844434050293759691920353603910252423589801692509604990456983381446057806605054815826196762770229375731294049893887122518519078197496119296 : Int) = (-5513937122189175176039392589093258492985678475128256807812503652678198965439267813821204238303960734957119463282688613921393403410177845453801380492028654294815 : Int) * 114483852588294842597952417940564031751622154871633645494476687615166162762345390065468286290962753337565465737980428701504547339526779067 * 10270908735933865892180985857640935796335629123054900932038508163790228145908223362125586005255145914074166017887524566306884663095444898829319865370745226919936 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082F01LogY) * q11EdgeS001G010082F01LogP6) / ((1 : Rat) - (q11EdgeS001G010082F01LogY ^ 2))))) = N3.frac (-5513937122189175176039392589093258492985678475128256807812503652678198965439267813821204238303960734957119463282688613921393403410177845453801380492028654294815) (112979996095272524813990844434050293759691920353603910252423589801692509604990456983381446057806605054815826196762770229375731294049893887122518519078197496119296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (112979996095272524813990844434050293759691920353603910252423589801692509604990456983381446057806605054815826196762770229375731294049893887122518519078197496119296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1047138874061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (112979996095272524813990844434050293759691920353603910252423589801692509604990456983381446057806605054815826196762770229375731294049893887122518519078197496119296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5513937122189175176039392589093258492985678475128256807812503652678198965439267813821204238303960734957119463282688613921393403410177845453801380492028654294815 : Int) * 1047138874061 + (1 : Int) * 112979996095272524813990844434050293759691920353603910252423589801692509604990456983381446057806605054815826196762770229375731294049893887122518519078197496119296) * (112979996095272524813990844434050293759691920353603910252423589801692509604990456983381446057806605054815826196762770229375731294049893887122518519078197496119296 : Int) = (-5513937122081281181370743709251172463464743082981871015785576785918803830110379807749596692757892710956420912585225715027795902037245066997616404208457660667679 : Int) * 112979996095272524813990844434050293759691920353603910252423589801692509604990456983381446057806605054815826196762770229375731294049893887122518519078197496119296 * 1047138874061 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082F01LogY) * q11EdgeS001G010082F01LogP6) / ((1 : Rat) - (q11EdgeS001G010082F01LogY ^ 2))))) + ((q11EdgeS001G010082F01LogUp - q11EdgeS001G010082F01LogDown) / q11EdgeS001G010082F01LogDown)) = N3.frac (-5513937122081281181370743709251172463464743082981871015785576785918803830110379807749596692757892710956420912585225715027795902037245066997616404208457660667679) (112979996095272524813990844434050293759691920353603910252423589801692509604990456983381446057806605054815826196762770229375731294049893887122518519078197496119296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G010082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (112979996095272524813990844434050293759691920353603910252423589801692509604990456983381446057806605054815826196762770229375731294049893887122518519078197496119296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (53873060271869909674640104500794550781103096176912264944278521443220381548400143138590548542884161498458779428845772852599969527268359130440959224261378048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5513937122081281181370743709251172463464743082981871015785576785918803830110379807749596692757892710956420912585225715027795902037245066997616404208457660667679 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 112979996095272524813990844434050293759691920353603910252423589801692509604990456983381446057806605054815826196762770229375731294049893887122518519078197496119296) * (53873060271869909674640104500794550781103096176912264944278521443220381548400143138590548542884161498458779428845772852599969527268359130440959224261378048000000000000000000000 : Int) = (146738589234526558842786594680732822921522638941543907839293401217934133106623603408554220997997350307729770472207839079804290499553215318366243934439849427398505495238327127381 : Int) * 112979996095272524813990844434050293759691920353603910252423589801692509604990456983381446057806605054815826196762770229375731294049893887122518519078197496119296 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082F01LogY) * q11EdgeS001G010082F01LogP6) / ((1 : Rat) - (q11EdgeS001G010082F01LogY ^ 2))))) + ((q11EdgeS001G010082F01LogUp - q11EdgeS001G010082F01LogDown) / q11EdgeS001G010082F01LogDown)) + ((q11EdgeS001G010082F01LogK : Rat) * L2.hi)) = N3.frac (146738589234526558842786594680732822921522638941543907839293401217934133106623603408554220997997350307729770472207839079804290499553215318366243934439849427398505495238327127381) (53873060271869909674640104500794550781103096176912264944278521443220381548400143138590548542884161498458779428845772852599969527268359130440959224261378048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (53873060271869909674640104500794550781103096176912264944278521443220381548400143138590548542884161498458779428845772852599969527268359130440959224261378048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2994832376192 : Int) * 53873060271869909674640104500794550781103096176912264944278521443220381548400143138590548542884161498458779428845772852599969527268359130440959224261378048000000000000000000000 ≤ (146738589234475110976532149216266947572663750381730263874248707069626354370845409165468852832372940086938672930046093879948519304678453038534529471478668564038636456620090208939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12563880758274555839655715990177048094714571154897230320151381076775257003350841511262830254077487346053560606055083192074679197356958409272002923055033757852196854479835889664 rfl
  have hInt115 : (146738589234475110976532149216266947572663750381730263874248707069626354370845409165468852832372940086938672930046093879948519304678453038534529471478668564038636456620090208939 : Int) * 1099511627776 < ((2994832376192 : Int)+1) * 53873060271869909674640104500794550781103096176912264944278521443220381548400143138590548542884161498458779428845772852599969527268359130440959224261378048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41309179513595353834984388510617502686388525022015034624127140366445124545049301627327718288806674152405218822790689660525290329911400721168956301206344290147803145520164110335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082F01LogY) * q11EdgeS001G010082F01LogP6) / ((1 : Rat) - (q11EdgeS001G010082F01LogY ^ 2))))) + ((q11EdgeS001G010082F01LogK : Rat) * L2.lo))) = N3.frac (2994832376192) 1099511627776 := root129_rdn_cert (2994832376192 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (53873060271869909674640104500794550781103096176912264944278521443220381548400143138590548542884161498458779428845772852599969527268359130440959224261378048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2994832376194 : Int)-1) * 53873060271869909674640104500794550781103096176912264944278521443220381548400143138590548542884161498458779428845772852599969527268359130440959224261378048000000000000000000000 < (146738589234526558842786594680732822921522638941543907839293401217934133106623603408554220997997350307729770472207839079804290499553215318366243934439849427398505495238327127381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15258347657431918996110582717930921840495490198395472973820613251876637755656082686618731013184542879448035747582737244037092428901783798120675870744298835174076889861409734655 rfl
  have hInt119 : (146738589234526558842786594680732822921522638941543907839293401217934133106623603408554220997997350307729770472207839079804290499553215318366243934439849427398505495238327127381 : Int) * 1099511627776 ≤ (2994832376194 : Int) * 53873060271869909674640104500794550781103096176912264944278521443220381548400143138590548542884161498458779428845772852599969527268359130440959224261378048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38614712614437990678529521782863628940607605978516791970457908191343743792744060451971817529699618619010743681263035608562877098366575332320283353517079212825923110138590265344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082F01LogY) * q11EdgeS001G010082F01LogP6) / ((1 : Rat) - (q11EdgeS001G010082F01LogY ^ 2))))) + ((q11EdgeS001G010082F01LogUp - q11EdgeS001G010082F01LogDown) / q11EdgeS001G010082F01LogDown)) + ((q11EdgeS001G010082F01LogK : Rat) * L2.hi))) = N3.frac (2994832376194) 1099511627776 := root129_rup_cert (2994832376194 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G010082F01LogPositive.lo = N3.frac (23397127939) (8589934592) := rfl
  have hBridge122 : q11EdgeS001G010082F01LogPositive.hi = N3.frac (1497416188097) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2994832376192 : Int) * 8589934592 = (23397127939 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082F01LogY) * q11EdgeS001G010082F01LogP6) / ((1 : Rat) - (q11EdgeS001G010082F01LogY ^ 2))))) + ((q11EdgeS001G010082F01LogK : Rat) * L2.lo))) = q11EdgeS001G010082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2994832376194 : Int) * 549755813888 = (1497416188097 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G010082F01LogY * q11EdgeS001G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082F01LogY) * q11EdgeS001G010082F01LogP6) / ((1 : Rat) - (q11EdgeS001G010082F01LogY ^ 2))))) + ((q11EdgeS001G010082F01LogUp - q11EdgeS001G010082F01LogDown) / q11EdgeS001G010082F01LogDown)) + ((q11EdgeS001G010082F01LogK : Rat) * L2.hi))) = q11EdgeS001G010082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G010082F01LogValue : QI := ⟨((23397127939 : Rat) / 8589934592), ((1497416188097 : Rat) / 549755813888)⟩
theorem q11EdgeS001G010082F01LogValue_exact : logI q11EdgeS001G010082F01LogArgument = q11EdgeS001G010082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G010082F01LogArgument q11EdgeS001G010082F01LogK q11EdgeS001G010082F01LogPositive q11EdgeS001G010082F01LogValue q11EdgeS001G010082F01LogK_exact q11EdgeS001G010082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F01LogArgument = N3.frac (1492546620978777682503576674561938704856601) (97949780433508304960567109672690025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97949780433508304960567109672690025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97949780433508304960567109672690024999999 rfl
  have hInt7 : (0 : Int) * 97949780433508304960567109672690025000000 < (1492546620978777682503576674561938704856601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1492546620978777682503576674561938704856600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G010082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082F01LogPositive.lo = N3.frac (23397127939) (8589934592) := rfl
  have hBridge10 : q11EdgeS001G010082F01LogPositive.hi = N3.frac (1497416188097) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G010082F01LogValue.lo = N3.frac (23397127939) (8589934592) := rfl
  have hBridge12 : q11EdgeS001G010082F01LogValue.hi = N3.frac (1497416188097) (549755813888) := rfl
  have hInt13 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (23397127939 : Int) * 8589934592 = (23397127939 : Int) * 8589934592 := rfl
  have hBridge16 : q11EdgeS001G010082F01LogPositive.lo = q11EdgeS001G010082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1497416188097 : Int) * 549755813888 = (1497416188097 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G010082F01LogPositive.hi = q11EdgeS001G010082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G010082F01AtanMagnitude : Rat := ((1221383456160815922949 : Rat) / 27732183387500000000)
def q11EdgeS001G010082F01AtanReduced : Rat := ((27732183387500000000 : Rat) / 1221383456160815922949)
def q11EdgeS001G010082F01AtanRatio : Rat := ((27732183387500000000 : Rat) / 1221383456160815922949)
def q11EdgeS001G010082F01AtanDown : Rat := ((24965016469 : Rat) / 1099511627776)
def q11EdgeS001G010082F01AtanUp : Rat := ((12482508235 : Rat) / 549755813888)
def q11EdgeS001G010082F01AtanIndex : Nat := 0
theorem q11EdgeS001G010082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G010082F01AtanArgument = q11EdgeS001G010082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G010082F01AtanArgument = N3.frac (1221383456160815922949) (27732183387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (0 : Int) * 27732183387500000000 ≤ (1221383456160815922949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221383456160815922949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G010082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G010082F01AtanMagnitude = N3.frac (1221383456160815922949) (27732183387500000000) := rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1221383456160815922949 : Int) * 27732183387500000000 = (1221383456160815922949 : Int) * 27732183387500000000 := rfl
  have hBridge11 : q11EdgeS001G010082F01AtanArgument = q11EdgeS001G010082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G010082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G010082F01AtanMagnitude = q11EdgeS001G010082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G010082F01AtanMagnitude = N3.frac (1221383456160815922949) (27732183387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (1 : Int) * 27732183387500000000 < (1221383456160815922949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1193651272773315922948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G010082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1221383456160815922949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1221383456160815922949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27732183387500000000 * (1221383456160815922949 : Int) = (27732183387500000000 : Int) * 1 * (1221383456160815922949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G010082F01AtanMagnitude) = N3.frac (27732183387500000000) (1221383456160815922949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G010082F01AtanReduced = N3.frac (27732183387500000000) (1221383456160815922949) := rfl
  have hInt14 : (1221383456160815922949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1221383456160815922949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27732183387500000000 : Int) * 1221383456160815922949 = (27732183387500000000 : Int) * 1221383456160815922949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G010082F01AtanMagnitude) = q11EdgeS001G010082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G010082F01AtanIndex_exact : atIdx q11EdgeS001G010082F01AtanReduced = q11EdgeS001G010082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G010082F01AtanReduced = N3.frac (27732183387500000000) (1221383456160815922949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1221383456160815922949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1221383456160815922948 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27732183387500000000 : Int) * 8 < (1 : Int) * 1221383456160815922949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 999525989060815922948 rfl
  have hBridge13 : q11EdgeS001G010082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G010082F01AtanIndex]
theorem q11EdgeS001G010082F01AtanRatio_exact : (q11EdgeS001G010082F01AtanReduced - (q11EdgeS001G010082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G010082F01AtanReduced * ((q11EdgeS001G010082F01AtanIndex : Rat) / 4)) = q11EdgeS001G010082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G010082F01AtanReduced = N3.frac (27732183387500000000) (1221383456160815922949) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G010082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G010082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G010082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G010082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1221383456160815922949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1221383456160815922949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27732183387500000000 : Int) * 1 - (0 : Int) * 1221383456160815922949) * (1221383456160815922949 : Int) = (27732183387500000000 : Int) * 1221383456160815922949 * 1 := rfl
  have hBridge16 : (q11EdgeS001G010082F01AtanReduced - ((q11EdgeS001G010082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (27732183387500000000) (1221383456160815922949) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1221383456160815922949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27732183387500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1221383456160815922949 * 1 := rfl
  have hBridge22 : (q11EdgeS001G010082F01AtanReduced * ((q11EdgeS001G010082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G010082F01AtanReduced * ((q11EdgeS001G010082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1221383456160815922949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1221383456160815922949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27732183387500000000 : Int) * 1 * (1221383456160815922949 : Int) = (27732183387500000000 : Int) * 1221383456160815922949 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082F01AtanReduced - ((q11EdgeS001G010082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082F01AtanReduced * ((q11EdgeS001G010082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27732183387500000000) (1221383456160815922949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G010082F01AtanRatio = N3.frac (27732183387500000000) (1221383456160815922949) := rfl
  have hInt35 : (1221383456160815922949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1221383456160815922949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27732183387500000000 : Int) * 1221383456160815922949 = (27732183387500000000 : Int) * 1221383456160815922949 := rfl
  have hBridge38 : ((q11EdgeS001G010082F01AtanReduced - ((q11EdgeS001G010082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082F01AtanReduced * ((q11EdgeS001G010082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G010082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G010082F01AtanDown_exact : rdn q11EdgeS001G010082F01AtanRatio = q11EdgeS001G010082F01AtanDown := by
  have hBridge1 : q11EdgeS001G010082F01AtanRatio = N3.frac (27732183387500000000) (1221383456160815922949) := rfl
  have hInt2 : 0 < (1221383456160815922949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24965016469 : Int) * 1221383456160815922949 ≤ (27732183387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153761742300779952919 rfl
  have hInt4 : (27732183387500000000 : Int) * 1099511627776 < ((24965016469 : Int)+1) * 1221383456160815922949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067621713860035970029 rfl
  have hBridge5 : (rdn q11EdgeS001G010082F01AtanRatio) = N3.frac (24965016469) 1099511627776 := root129_rdn_cert (24965016469 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082F01AtanDown = N3.frac (24965016469) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24965016469 : Int) * 1099511627776 = (24965016469 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G010082F01AtanRatio) = q11EdgeS001G010082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G010082F01AtanUp_exact : rup q11EdgeS001G010082F01AtanRatio = q11EdgeS001G010082F01AtanUp := by
  have hBridge1 : q11EdgeS001G010082F01AtanRatio = N3.frac (27732183387500000000) (1221383456160815922949) := rfl
  have hInt2 : 0 < (1221383456160815922949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24965016470 : Int)-1) * 1221383456160815922949 < (27732183387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153761742300779952918 rfl
  have hInt4 : (27732183387500000000 : Int) * 1099511627776 ≤ (24965016470 : Int) * 1221383456160815922949 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1067621713860035970030 rfl
  have hBridge5 : (rup q11EdgeS001G010082F01AtanRatio) = N3.frac (24965016470) 1099511627776 := root129_rup_cert (24965016470 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082F01AtanUp = N3.frac (12482508235) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24965016470 : Int) * 549755813888 = (12482508235 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G010082F01AtanRatio) = q11EdgeS001G010082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G010082F01AtanH0 : Rat := ((8945958699686955936351775357265275643109656400753632396681227016422592158877940979231628083627078796141472005181870690654013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G010082F01AtanH1 : Rat := ((2466302181994673587408505228640416450701006464590308349073602658578622203668334748318052715977782107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G010082F01AtanH2 : Rat := ((1223974309086380483652823709598952499114842116915777751812708914419407554893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G010082F01AtanH3 : Rat := ((144630669724783472193762824968076450677341704248975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G010082F01AtanH4 : Rat := ((13292574747335243950716287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G010082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082F01AtanP1 : Rat := ((623252047297441227961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G010082F01AtanP2 : Rat := ((388443114460451917466245056424947568217521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G010082F01AtanP3 : Rat := ((242097966346070955064024379122636027110024241841147262195304681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G010082F01AtanP4 : Rat := ((150888053171735749547734407507966430632947574661982176537378233386336663925171385441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G010082F01AtanP5 : Rat := ((94041288052009476268750535854953119253928394569195777676833064062851332376458945439188394829950677515801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G010082F01AtanP6 : Rat := ((58611425308903304745120509858932074499919999481650685434670027350867807956766092341474386156746273280200881396010762420511761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G010082F01AtanH6_exact : hsum (-q11EdgeS001G010082F01AtanDown ^ 2) 6 0 = q11EdgeS001G010082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G010082F01AtanDown = N3.frac (24965016469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24965016469 : Int) * (24965016469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (623252047297441227961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F01AtanDown ^ 2) = (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) := pow_two q11EdgeS001G010082F01AtanDown
  have hBridge8 : (q11EdgeS001G010082F01AtanDown ^ 2) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F01AtanDown ^ 2)) = N3.frac (-623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G010082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G010082F01AtanH5_exact : hsum (-q11EdgeS001G010082F01AtanDown ^ 2) 5 1 = q11EdgeS001G010082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G010082F01AtanDown = N3.frac (24965016469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24965016469 : Int) * (24965016469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (623252047297441227961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F01AtanDown ^ 2) = (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) := pow_two q11EdgeS001G010082F01AtanDown
  have hBridge8 : (q11EdgeS001G010082F01AtanDown ^ 2) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F01AtanDown ^ 2)) = N3.frac (-623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-623252047297441227961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F01AtanDown ^ 2)) * q11EdgeS001G010082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082F01AtanDown ^ 2)) * q11EdgeS001G010082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082F01AtanDown ^ 2)) * q11EdgeS001G010082F01AtanH6)) = q11EdgeS001G010082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F01AtanDown ^ 2) 5 0 q11EdgeS001G010082F01AtanH6 q11EdgeS001G010082F01AtanH5 q11EdgeS001G010082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8664a8885a9469a1 : q11EdgeS001G010082F01AtanH4 = N3.frac (13292574747335243950716287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G010082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F01AtanH4_exact : hsum (-q11EdgeS001G010082F01AtanDown ^ 2) 4 2 = q11EdgeS001G010082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G010082F01AtanDown = N3.frac (24965016469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24965016469 : Int) * (24965016469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (623252047297441227961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F01AtanDown ^ 2) = (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) := pow_two q11EdgeS001G010082F01AtanDown
  have hBridge8 : (q11EdgeS001G010082F01AtanDown ^ 2) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F01AtanDown ^ 2)) = N3.frac (-623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F01AtanH4 = N3.frac (13292574747335243950716287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8664a8885a9469a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-623252047297441227961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-623252047297441227961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F01AtanDown ^ 2)) * q11EdgeS001G010082F01AtanH5) = N3.frac (-623252047297441227961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-623252047297441227961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292574747335243950716287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082F01AtanDown ^ 2)) * q11EdgeS001G010082F01AtanH5)) = N3.frac (13292574747335243950716287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292574747335243950716287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292574747335243950716287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082F01AtanDown ^ 2)) * q11EdgeS001G010082F01AtanH5)) = q11EdgeS001G010082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F01AtanDown ^ 2) 4 1 q11EdgeS001G010082F01AtanH5 q11EdgeS001G010082F01AtanH4 q11EdgeS001G010082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4803e5b64e28f786 : q11EdgeS001G010082F01AtanH3 = N3.frac (144630669724783472193762824968076450677341704248975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G010082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F01AtanH3_exact : hsum (-q11EdgeS001G010082F01AtanDown ^ 2) 3 3 = q11EdgeS001G010082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G010082F01AtanDown = N3.frac (24965016469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24965016469 : Int) * (24965016469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (623252047297441227961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F01AtanDown ^ 2) = (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) := pow_two q11EdgeS001G010082F01AtanDown
  have hBridge8 : (q11EdgeS001G010082F01AtanDown ^ 2) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F01AtanDown ^ 2)) = N3.frac (-623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F01AtanH3 = N3.frac (144630669724783472193762824968076450677341704248975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4803e5b64e28f786
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F01AtanH4 = N3.frac (13292574747335243950716287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8664a8885a9469a1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-623252047297441227961 : Int) * (13292574747335243950716287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-8284624425130958343139067262224038370802500807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F01AtanDown ^ 2)) * q11EdgeS001G010082F01AtanH4) = N3.frac (-8284624425130958343139067262224038370802500807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-8284624425130958343139067262224038370802500807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144630669724783472193762824968076450677341704248975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082F01AtanDown ^ 2)) * q11EdgeS001G010082F01AtanH4)) = N3.frac (144630669724783472193762824968076450677341704248975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144630669724783472193762824968076450677341704248975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144630669724783472193762824968076450677341704248975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082F01AtanDown ^ 2)) * q11EdgeS001G010082F01AtanH4)) = q11EdgeS001G010082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F01AtanDown ^ 2) 3 2 q11EdgeS001G010082F01AtanH4 q11EdgeS001G010082F01AtanH3 q11EdgeS001G010082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c0bc9bca4129f94d : q11EdgeS001G010082F01AtanH2 = N3.frac (1223974309086380483652823709598952499114842116915777751812708914419407554893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G010082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F01AtanH2_exact : hsum (-q11EdgeS001G010082F01AtanDown ^ 2) 2 4 = q11EdgeS001G010082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G010082F01AtanDown = N3.frac (24965016469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24965016469 : Int) * (24965016469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (623252047297441227961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F01AtanDown ^ 2) = (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) := pow_two q11EdgeS001G010082F01AtanDown
  have hBridge8 : (q11EdgeS001G010082F01AtanDown ^ 2) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F01AtanDown ^ 2)) = N3.frac (-623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F01AtanH2 = N3.frac (1223974309086380483652823709598952499114842116915777751812708914419407554893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c0bc9bca4129f94d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F01AtanH3 = N3.frac (144630669724783472193762824968076450677341704248975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4803e5b64e28f786
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-623252047297441227961 : Int) * (144630669724783472193762824968076450677341704248975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-90141361007971349680291683178006470720844723805237233112836615275589975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F01AtanDown ^ 2)) * q11EdgeS001G010082F01AtanH3) = N3.frac (-90141361007971349680291683178006470720844723805237233112836615275589975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-90141361007971349680291683178006470720844723805237233112836615275589975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223974309086380483652823709598952499114842116915777751812708914419407554893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082F01AtanDown ^ 2)) * q11EdgeS001G010082F01AtanH3)) = N3.frac (1223974309086380483652823709598952499114842116915777751812708914419407554893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223974309086380483652823709598952499114842116915777751812708914419407554893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223974309086380483652823709598952499114842116915777751812708914419407554893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082F01AtanDown ^ 2)) * q11EdgeS001G010082F01AtanH3)) = q11EdgeS001G010082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F01AtanDown ^ 2) 2 3 q11EdgeS001G010082F01AtanH3 q11EdgeS001G010082F01AtanH2 q11EdgeS001G010082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_936b2a33bfd443d0 : q11EdgeS001G010082F01AtanH1 = N3.frac (2466302181994673587408505228640416450701006464590308349073602658578622203668334748318052715977782107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G010082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F01AtanH1_exact : hsum (-q11EdgeS001G010082F01AtanDown ^ 2) 1 5 = q11EdgeS001G010082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G010082F01AtanDown = N3.frac (24965016469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24965016469 : Int) * (24965016469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (623252047297441227961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F01AtanDown ^ 2) = (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) := pow_two q11EdgeS001G010082F01AtanDown
  have hBridge8 : (q11EdgeS001G010082F01AtanDown ^ 2) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F01AtanDown ^ 2)) = N3.frac (-623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F01AtanH1 = N3.frac (2466302181994673587408505228640416450701006464590308349073602658578622203668334748318052715977782107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_936b2a33bfd443d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F01AtanH2 = N3.frac (1223974309086380483652823709598952499114842116915777751812708914419407554893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c0bc9bca4129f94d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-623252047297441227961 : Int) * (1223974309086380483652823709598952499114842116915777751812708914419407554893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-762844493977557757744841985416241665117258731625600215230398456041579608305086958468494433963173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F01AtanDown ^ 2)) * q11EdgeS001G010082F01AtanH2) = N3.frac (-762844493977557757744841985416241665117258731625600215230398456041579608305086958468494433963173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-762844493977557757744841985416241665117258731625600215230398456041579608305086958468494433963173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466302181994673587408505228640416450701006464590308349073602658578622203668334748318052715977782107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082F01AtanDown ^ 2)) * q11EdgeS001G010082F01AtanH2)) = N3.frac (2466302181994673587408505228640416450701006464590308349073602658578622203668334748318052715977782107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466302181994673587408505228640416450701006464590308349073602658578622203668334748318052715977782107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466302181994673587408505228640416450701006464590308349073602658578622203668334748318052715977782107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082F01AtanDown ^ 2)) * q11EdgeS001G010082F01AtanH2)) = q11EdgeS001G010082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F01AtanDown ^ 2) 1 4 q11EdgeS001G010082F01AtanH2 q11EdgeS001G010082F01AtanH1 q11EdgeS001G010082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cee2509ce71aac22 : q11EdgeS001G010082F01AtanH0 = N3.frac (8945958699686955936351775357265275643109656400753632396681227016422592158877940979231628083627078796141472005181870690654013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G010082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F01AtanH0_exact : hsum (-q11EdgeS001G010082F01AtanDown ^ 2) 0 6 = q11EdgeS001G010082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G010082F01AtanDown = N3.frac (24965016469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24965016469 : Int) * (24965016469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (623252047297441227961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F01AtanDown ^ 2) = (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) := pow_two q11EdgeS001G010082F01AtanDown
  have hBridge8 : (q11EdgeS001G010082F01AtanDown ^ 2) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F01AtanDown ^ 2)) = N3.frac (-623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F01AtanH0 = N3.frac (8945958699686955936351775357265275643109656400753632396681227016422592158877940979231628083627078796141472005181870690654013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cee2509ce71aac22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F01AtanH1 = N3.frac (2466302181994673587408505228640416450701006464590308349073602658578622203668334748318052715977782107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_936b2a33bfd443d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-623252047297441227961 : Int) * (2466302181994673587408505228640416450701006464590308349073602658578622203668334748318052715977782107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1537127884182326805984573725160501442774171399627075277007653990751851410413760160093065488598789783932485703699373893827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F01AtanDown ^ 2)) * q11EdgeS001G010082F01AtanH1) = N3.frac (-1537127884182326805984573725160501442774171399627075277007653990751851410413760160093065488598789783932485703699373893827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1537127884182326805984573725160501442774171399627075277007653990751851410413760160093065488598789783932485703699373893827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945958699686955936351775357265275643109656400753632396681227016422592158877940979231628083627078796141472005181870690654013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082F01AtanDown ^ 2)) * q11EdgeS001G010082F01AtanH1)) = N3.frac (8945958699686955936351775357265275643109656400753632396681227016422592158877940979231628083627078796141472005181870690654013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945958699686955936351775357265275643109656400753632396681227016422592158877940979231628083627078796141472005181870690654013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945958699686955936351775357265275643109656400753632396681227016422592158877940979231628083627078796141472005181870690654013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082F01AtanDown ^ 2)) * q11EdgeS001G010082F01AtanH1)) = q11EdgeS001G010082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F01AtanDown ^ 2) 0 5 q11EdgeS001G010082F01AtanH1 q11EdgeS001G010082F01AtanH0 q11EdgeS001G010082F01AtanH1_exact hBridge33
theorem q11EdgeS001G010082F01AtanP0_exact : (q11EdgeS001G010082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G010082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G010082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2b87aa3af1af80f8 : q11EdgeS001G010082F01AtanP1 = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G010082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F01AtanP1_exact : (q11EdgeS001G010082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G010082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G010082F01AtanP1 = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b87aa3af1af80f8
  have hBridge2 : q11EdgeS001G010082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082F01AtanDown = N3.frac (24965016469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24965016469 : Int) * (24965016469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (623252047297441227961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F01AtanDown ^ 2) = (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) := pow_two q11EdgeS001G010082F01AtanDown
  have hBridge10 : (q11EdgeS001G010082F01AtanDown ^ 2) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (623252047297441227961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (623252047297441227961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F01AtanP0 * (q11EdgeS001G010082F01AtanDown ^ 2)) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (623252047297441227961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (623252047297441227961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F01AtanP0 * (q11EdgeS001G010082F01AtanDown ^ 2)) = q11EdgeS001G010082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F01AtanDown ^ 2) 0 q11EdgeS001G010082F01AtanP0 q11EdgeS001G010082F01AtanP1 q11EdgeS001G010082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9ebd3c6bb2592cd8 : q11EdgeS001G010082F01AtanP2 = N3.frac (388443114460451917466245056424947568217521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G010082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F01AtanP2_exact : (q11EdgeS001G010082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G010082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G010082F01AtanP2 = N3.frac (388443114460451917466245056424947568217521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9ebd3c6bb2592cd8
  have hBridge2 : q11EdgeS001G010082F01AtanP1 = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b87aa3af1af80f8
  have hBridge3 : q11EdgeS001G010082F01AtanDown = N3.frac (24965016469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24965016469 : Int) * (24965016469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (623252047297441227961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F01AtanDown ^ 2) = (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) := pow_two q11EdgeS001G010082F01AtanDown
  have hBridge10 : (q11EdgeS001G010082F01AtanDown ^ 2) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (623252047297441227961 : Int) * (623252047297441227961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (388443114460451917466245056424947568217521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F01AtanP1 * (q11EdgeS001G010082F01AtanDown ^ 2)) = N3.frac (388443114460451917466245056424947568217521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (388443114460451917466245056424947568217521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (388443114460451917466245056424947568217521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F01AtanP1 * (q11EdgeS001G010082F01AtanDown ^ 2)) = q11EdgeS001G010082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F01AtanDown ^ 2) 1 q11EdgeS001G010082F01AtanP1 q11EdgeS001G010082F01AtanP2 q11EdgeS001G010082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f0830a1923f84d82 : q11EdgeS001G010082F01AtanP3 = N3.frac (242097966346070955064024379122636027110024241841147262195304681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G010082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F01AtanP3_exact : (q11EdgeS001G010082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G010082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G010082F01AtanP3 = N3.frac (242097966346070955064024379122636027110024241841147262195304681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f0830a1923f84d82
  have hBridge2 : q11EdgeS001G010082F01AtanP2 = N3.frac (388443114460451917466245056424947568217521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9ebd3c6bb2592cd8
  have hBridge3 : q11EdgeS001G010082F01AtanDown = N3.frac (24965016469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24965016469 : Int) * (24965016469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (623252047297441227961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F01AtanDown ^ 2) = (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) := pow_two q11EdgeS001G010082F01AtanDown
  have hBridge10 : (q11EdgeS001G010082F01AtanDown ^ 2) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (388443114460451917466245056424947568217521 : Int) * (623252047297441227961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (242097966346070955064024379122636027110024241841147262195304681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F01AtanP2 * (q11EdgeS001G010082F01AtanDown ^ 2)) = N3.frac (242097966346070955064024379122636027110024241841147262195304681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (242097966346070955064024379122636027110024241841147262195304681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (242097966346070955064024379122636027110024241841147262195304681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F01AtanP2 * (q11EdgeS001G010082F01AtanDown ^ 2)) = q11EdgeS001G010082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F01AtanDown ^ 2) 2 q11EdgeS001G010082F01AtanP2 q11EdgeS001G010082F01AtanP3 q11EdgeS001G010082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8f9a7be1922f5b56 : q11EdgeS001G010082F01AtanP4 = N3.frac (150888053171735749547734407507966430632947574661982176537378233386336663925171385441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G010082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F01AtanP4_exact : (q11EdgeS001G010082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G010082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G010082F01AtanP4 = N3.frac (150888053171735749547734407507966430632947574661982176537378233386336663925171385441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8f9a7be1922f5b56
  have hBridge2 : q11EdgeS001G010082F01AtanP3 = N3.frac (242097966346070955064024379122636027110024241841147262195304681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f0830a1923f84d82
  have hBridge3 : q11EdgeS001G010082F01AtanDown = N3.frac (24965016469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24965016469 : Int) * (24965016469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (623252047297441227961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F01AtanDown ^ 2) = (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) := pow_two q11EdgeS001G010082F01AtanDown
  have hBridge10 : (q11EdgeS001G010082F01AtanDown ^ 2) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (242097966346070955064024379122636027110024241841147262195304681 : Int) * (623252047297441227961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (150888053171735749547734407507966430632947574661982176537378233386336663925171385441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F01AtanP3 * (q11EdgeS001G010082F01AtanDown ^ 2)) = N3.frac (150888053171735749547734407507966430632947574661982176537378233386336663925171385441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (150888053171735749547734407507966430632947574661982176537378233386336663925171385441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (150888053171735749547734407507966430632947574661982176537378233386336663925171385441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F01AtanP3 * (q11EdgeS001G010082F01AtanDown ^ 2)) = q11EdgeS001G010082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F01AtanDown ^ 2) 3 q11EdgeS001G010082F01AtanP3 q11EdgeS001G010082F01AtanP4 q11EdgeS001G010082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_006961c608f2739d : q11EdgeS001G010082F01AtanP5 = N3.frac (94041288052009476268750535854953119253928394569195777676833064062851332376458945439188394829950677515801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G010082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F01AtanP5_exact : (q11EdgeS001G010082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G010082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G010082F01AtanP5 = N3.frac (94041288052009476268750535854953119253928394569195777676833064062851332376458945439188394829950677515801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_006961c608f2739d
  have hBridge2 : q11EdgeS001G010082F01AtanP4 = N3.frac (150888053171735749547734407507966430632947574661982176537378233386336663925171385441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8f9a7be1922f5b56
  have hBridge3 : q11EdgeS001G010082F01AtanDown = N3.frac (24965016469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24965016469 : Int) * (24965016469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (623252047297441227961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F01AtanDown ^ 2) = (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) := pow_two q11EdgeS001G010082F01AtanDown
  have hBridge10 : (q11EdgeS001G010082F01AtanDown ^ 2) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (150888053171735749547734407507966430632947574661982176537378233386336663925171385441 : Int) * (623252047297441227961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (94041288052009476268750535854953119253928394569195777676833064062851332376458945439188394829950677515801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F01AtanP4 * (q11EdgeS001G010082F01AtanDown ^ 2)) = N3.frac (94041288052009476268750535854953119253928394569195777676833064062851332376458945439188394829950677515801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94041288052009476268750535854953119253928394569195777676833064062851332376458945439188394829950677515801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (94041288052009476268750535854953119253928394569195777676833064062851332376458945439188394829950677515801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F01AtanP4 * (q11EdgeS001G010082F01AtanDown ^ 2)) = q11EdgeS001G010082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F01AtanDown ^ 2) 4 q11EdgeS001G010082F01AtanP4 q11EdgeS001G010082F01AtanP5 q11EdgeS001G010082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_62d372433774dd4b : q11EdgeS001G010082F01AtanP6 = N3.frac (58611425308903304745120509858932074499919999481650685434670027350867807956766092341474386156746273280200881396010762420511761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G010082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F01AtanP6_exact : (q11EdgeS001G010082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G010082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G010082F01AtanP6 = N3.frac (58611425308903304745120509858932074499919999481650685434670027350867807956766092341474386156746273280200881396010762420511761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_62d372433774dd4b
  have hBridge2 : q11EdgeS001G010082F01AtanP5 = N3.frac (94041288052009476268750535854953119253928394569195777676833064062851332376458945439188394829950677515801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_006961c608f2739d
  have hBridge3 : q11EdgeS001G010082F01AtanDown = N3.frac (24965016469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24965016469 : Int) * (24965016469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (623252047297441227961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F01AtanDown ^ 2) = (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanDown) := pow_two q11EdgeS001G010082F01AtanDown
  have hBridge10 : (q11EdgeS001G010082F01AtanDown ^ 2) = N3.frac (623252047297441227961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94041288052009476268750535854953119253928394569195777676833064062851332376458945439188394829950677515801 : Int) * (623252047297441227961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (58611425308903304745120509858932074499919999481650685434670027350867807956766092341474386156746273280200881396010762420511761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F01AtanP5 * (q11EdgeS001G010082F01AtanDown ^ 2)) = N3.frac (58611425308903304745120509858932074499919999481650685434670027350867807956766092341474386156746273280200881396010762420511761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58611425308903304745120509858932074499919999481650685434670027350867807956766092341474386156746273280200881396010762420511761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (58611425308903304745120509858932074499919999481650685434670027350867807956766092341474386156746273280200881396010762420511761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F01AtanP5 * (q11EdgeS001G010082F01AtanDown ^ 2)) = q11EdgeS001G010082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F01AtanDown ^ 2) 5 q11EdgeS001G010082F01AtanP5 q11EdgeS001G010082F01AtanP6 q11EdgeS001G010082F01AtanP5_exact hBridge19
def q11EdgeS001G010082F01AtanSeries : QI := ⟨((3509956637561664323760894877536035341511820461805435591309942973950337691153149656763192667057032030999465043588979916347610624053224642022423307951290065243251 : Rat) / (45045 * 2 ^ 520)), ((3509956637702283487220018967521510146225816521523685353265321464883644650517983539037147019616233600927489821387338036212283891695410586142371053111150126150541 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G010082F01AtanShifted : QI := ⟨((3509956637561664323760894877536035341511820461805435591309942973950337691153149656763192667057032030999465043588979916347610624053224642022423307951290065243251 : Rat) / (45045 * 2 ^ 520)), ((3509956637702283487220018967521510146225816521523685353265321464883644650517983539037147019616233600927489821387338036212283891695410586142371053111150126150541 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G010082F01AtanPositive : QI := ⟨((4565327485750573287987009745632254989194994981794188554198686045548382137301364777790452363634821647525738650771864128628363060123512837039825847529436708651570271147356936807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4565327485753255385693464711538148946166018452929419632454055857057909247206231337745505432450044771306898557642369388541560654737708833939347735213943661918832415098027812249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G010082F01AtanValue : QI := ⟨((1702148098553 : Rat) / 1099511627776), ((1702148098555 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c35cd191f0f451ea : q11EdgeS001G010082F01AtanSeries.lo = N3.frac (3509956637561664323760894877536035341511820461805435591309942973950337691153149656763192667057032030999465043588979916347610624053224642022423307951290065243251) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b4f81164c573e1c2 : q11EdgeS001G010082F01AtanSeries.hi = N3.frac (3509956637702283487220018967521510146225816521523685353265321464883644650517983539037147019616233600927489821387338036212283891695410586142371053111150126150541) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F01AtanSeries_exact : atser q11EdgeS001G010082F01AtanRatio = q11EdgeS001G010082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G010082F01AtanRatio q11EdgeS001G010082F01AtanDown q11EdgeS001G010082F01AtanUp q11EdgeS001G010082F01AtanH0 q11EdgeS001G010082F01AtanP6 q11EdgeS001G010082F01AtanSeries
    q11EdgeS001G010082F01AtanDown_exact q11EdgeS001G010082F01AtanUp_exact q11EdgeS001G010082F01AtanH0_exact q11EdgeS001G010082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F01AtanDown = N3.frac (24965016469) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G010082F01AtanUp = N3.frac (12482508235) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G010082F01AtanH0 = N3.frac (8945958699686955936351775357265275643109656400753632396681227016422592158877940979231628083627078796141472005181870690654013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cee2509ce71aac22
  have hBridge7 : q11EdgeS001G010082F01AtanP6 = N3.frac (58611425308903304745120509858932074499919999481650685434670027350867807956766092341474386156746273280200881396010762420511761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_62d372433774dd4b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (24965016469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24965016469 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G010082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (24965016469 : Int) * (8945958699686955936351775357265275643109656400753632396681227016422592158877940979231628083627078796141472005181870690654013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (223336006268678680095499387571515965232057138417745696794718773408117746710058061107327582073432931400032542263267855132405838925940097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanH0) = N3.frac (223336006268678680095499387571515965232057138417745696794718773408117746710058061107327582073432931400032542263267855132405838925940097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24965016469 : Int) * (58611425308903304745120509858932074499919999481650685434670027350867807956766092341474386156746273280200881396010762420511761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1463235198108334415290459376017916106642837726241880825181675656395095267082594735285682822144836327894589655679724394729322416773191909 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanP6) = N3.frac (1463235198108334415290459376017916106642837726241880825181675656395095267082594735285682822144836327894589655679724394729322416773191909) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1463235198108334415290459376017916106642837726241880825181675656395095267082594735285682822144836327894589655679724394729322416773191909 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1463235198108334415290459376017916106642837726241880825181675656395095267082594735285682822144836327894589655679724394729322416773191909 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanP6) / (13 : Rat)) = N3.frac (1463235198108334415290459376017916106642837726241880825181675656395095267082594735285682822144836327894589655679724394729322416773191909) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((223336006268678680095499387571515965232057138417745696794718773408117746710058061107327582073432931400032542263267855132405838925940097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1463235198108334415290459376017916106642837726241880825181675656395095267082594735285682822144836327894589655679724394729322416773191909 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3509956637561664323760894877536035341511820461805435591309942973950337691153149656763192667057032030999465043588979916347610624053224642022423307951290065243251 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanH0) - ((q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanP6) / (13 : Rat))) = N3.frac (3509956637561664323760894877536035341511820461805435591309942973950337691153149656763192667057032030999465043588979916347610624053224642022423307951290065243251) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((223336006268678680095499387571515965232057138417745696794718773408117746710058061107327582073432931400032542263267855132405838925940097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1463235198108334415290459376017916106642837726241880825181675656395095267082594735285682822144836327894589655679724394729322416773191909 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3509956637561664323771035097458926099009783345281239749928977839393193925271658669062010677257914412514994825546443632099920130367085132077897512299528285172621 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanH0) + ((q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanP6) / (13 : Rat))) = N3.frac (3509956637561664323771035097458926099009783345281239749928977839393193925271658669062010677257914412514994825546443632099920130367085132077897512299528285172621) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12482508235 : Int) * 1099511627776 - (24965016469 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G010082F01AtanUp - q11EdgeS001G010082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3509956637561664323771035097458926099009783345281239749928977839393193925271658669062010677257914412514994825546443632099920130367085132077897512299528285172621 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3509956637702283487220018967521510146225816521523685353265321464883644650517983539037147019616233600927489821387338036212283891695410586142371053111150126150541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanH0) + ((q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G010082F01AtanUp - q11EdgeS001G010082F01AtanDown)) = N3.frac (3509956637702283487220018967521510146225816521523685353265321464883644650517983539037147019616233600927489821387338036212283891695410586142371053111150126150541) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G010082F01AtanSeries.lo = N3.frac (3509956637561664323760894877536035341511820461805435591309942973950337691153149656763192667057032030999465043588979916347610624053224642022423307951290065243251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c35cd191f0f451ea
  have hBridge52 : q11EdgeS001G010082F01AtanSeries.hi = N3.frac (3509956637702283487220018967521510146225816521523685353265321464883644650517983539037147019616233600927489821387338036212283891695410586142371053111150126150541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4f81164c573e1c2
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3509956637561664323760894877536035341511820461805435591309942973950337691153149656763192667057032030999465043588979916347610624053224642022423307951290065243251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3509956637561664323760894877536035341511820461805435591309942973950337691153149656763192667057032030999465043588979916347610624053224642022423307951290065243251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanH0) - ((q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanP6) / (13 : Rat))) = q11EdgeS001G010082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3509956637702283487220018967521510146225816521523685353265321464883644650517983539037147019616233600927489821387338036212283891695410586142371053111150126150541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3509956637702283487220018967521510146225816521523685353265321464883644650517983539037147019616233600927489821387338036212283891695410586142371053111150126150541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanH0) + ((q11EdgeS001G010082F01AtanDown * q11EdgeS001G010082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G010082F01AtanUp - q11EdgeS001G010082F01AtanDown)) = q11EdgeS001G010082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_311a02f15fa28f00 : q11EdgeS001G010082F01AtanShifted.lo = N3.frac (3509956637561664323760894877536035341511820461805435591309942973950337691153149656763192667057032030999465043588979916347610624053224642022423307951290065243251) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81fc7be89f9f918e : q11EdgeS001G010082F01AtanShifted.hi = N3.frac (3509956637702283487220018967521510146225816521523685353265321464883644650517983539037147019616233600927489821387338036212283891695410586142371053111150126150541) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F01AtanShifted_exact : atanS q11EdgeS001G010082F01AtanReduced = q11EdgeS001G010082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G010082F01AtanReduced q11EdgeS001G010082F01AtanRatio q11EdgeS001G010082F01AtanIndex q11EdgeS001G010082F01AtanSeries q11EdgeS001G010082F01AtanShifted
    q11EdgeS001G010082F01AtanIndex_exact q11EdgeS001G010082F01AtanRatio_exact q11EdgeS001G010082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F01AtanSeries.lo = N3.frac (3509956637561664323760894877536035341511820461805435591309942973950337691153149656763192667057032030999465043588979916347610624053224642022423307951290065243251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c35cd191f0f451ea
  have hBridge5 : q11EdgeS001G010082F01AtanSeries.hi = N3.frac (3509956637702283487220018967521510146225816521523685353265321464883644650517983539037147019616233600927489821387338036212283891695410586142371053111150126150541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4f81164c573e1c2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3509956637561664323760894877536035341511820461805435591309942973950337691153149656763192667057032030999465043588979916347610624053224642022423307951290065243251 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3509956637561664323760894877536035341511820461805435591309942973950337691153149656763192667057032030999465043588979916347610624053224642022423307951290065243251 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G010082F01AtanSeries.lo) = N3.frac (3509956637561664323760894877536035341511820461805435591309942973950337691153149656763192667057032030999465043588979916347610624053224642022423307951290065243251) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3509956637702283487220018967521510146225816521523685353265321464883644650517983539037147019616233600927489821387338036212283891695410586142371053111150126150541 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3509956637702283487220018967521510146225816521523685353265321464883644650517983539037147019616233600927489821387338036212283891695410586142371053111150126150541 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G010082F01AtanSeries.hi) = N3.frac (3509956637702283487220018967521510146225816521523685353265321464883644650517983539037147019616233600927489821387338036212283891695410586142371053111150126150541) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G010082F01AtanShifted.lo = N3.frac (3509956637561664323760894877536035341511820461805435591309942973950337691153149656763192667057032030999465043588979916347610624053224642022423307951290065243251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_311a02f15fa28f00
  have hBridge17 : q11EdgeS001G010082F01AtanShifted.hi = N3.frac (3509956637702283487220018967521510146225816521523685353265321464883644650517983539037147019616233600927489821387338036212283891695410586142371053111150126150541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81fc7be89f9f918e
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3509956637561664323760894877536035341511820461805435591309942973950337691153149656763192667057032030999465043588979916347610624053224642022423307951290065243251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3509956637561664323760894877536035341511820461805435591309942973950337691153149656763192667057032030999465043588979916347610624053224642022423307951290065243251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G010082F01AtanSeries.lo) = q11EdgeS001G010082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3509956637702283487220018967521510146225816521523685353265321464883644650517983539037147019616233600927489821387338036212283891695410586142371053111150126150541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3509956637702283487220018967521510146225816521523685353265321464883644650517983539037147019616233600927489821387338036212283891695410586142371053111150126150541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G010082F01AtanSeries.hi) = q11EdgeS001G010082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G010082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6ebc1ce0c970d5fd : q11EdgeS001G010082F01AtanPositive.lo = N3.frac (4565327485750573287987009745632254989194994981794188554198686045548382137301364777790452363634821647525738650771864128628363060123512837039825847529436708651570271147356936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_061cea0b61d1dcd6 : q11EdgeS001G010082F01AtanPositive.hi = N3.frac (4565327485753255385693464711538148946166018452929419632454055857057909247206231337745505432450044771306898557642369388541560654737708833939347735213943661918832415098027812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F01AtanPositive_exact : atanP q11EdgeS001G010082F01AtanMagnitude = q11EdgeS001G010082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G010082F01AtanMagnitude q11EdgeS001G010082F01AtanReduced q11EdgeS001G010082F01AtanShifted q11EdgeS001G010082F01AtanPositive
    q11EdgeS001G010082F01AtanReduced_exact q11EdgeS001G010082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F01AtanMagnitude = N3.frac (1221383456160815922949) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (1 : Int) * 27732183387500000000 < (1221383456160815922949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1193651272773315922948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G010082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G010082F01AtanShifted.lo = N3.frac (3509956637561664323760894877536035341511820461805435591309942973950337691153149656763192667057032030999465043588979916347610624053224642022423307951290065243251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_311a02f15fa28f00
  have hBridge24 : q11EdgeS001G010082F01AtanShifted.hi = N3.frac (3509956637702283487220018967521510146225816521523685353265321464883644650517983539037147019616233600927489821387338036212283891695410586142371053111150126150541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81fc7be89f9f918e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3509956637702283487220018967521510146225816521523685353265321464883644650517983539037147019616233600927489821387338036212283891695410586142371053111150126150541 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4565327485750573287987009745632254989194994981794188554198686045548382137301364777790452363634821647525738650771864128628363060123512837039825847529436708651570271147356936807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082F01AtanShifted.hi) = N3.frac (4565327485750573287987009745632254989194994981794188554198686045548382137301364777790452363634821647525738650771864128628363060123512837039825847529436708651570271147356936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3509956637561664323760894877536035341511820461805435591309942973950337691153149656763192667057032030999465043588979916347610624053224642022423307951290065243251 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4565327485753255385693464711538148946166018452929419632454055857057909247206231337745505432450044771306898557642369388541560654737708833939347735213943661918832415098027812249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082F01AtanShifted.lo) = N3.frac (4565327485753255385693464711538148946166018452929419632454055857057909247206231337745505432450044771306898557642369388541560654737708833939347735213943661918832415098027812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G010082F01AtanPositive.lo = N3.frac (4565327485750573287987009745632254989194994981794188554198686045548382137301364777790452363634821647525738650771864128628363060123512837039825847529436708651570271147356936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ebc1ce0c970d5fd
  have hBridge46 : q11EdgeS001G010082F01AtanPositive.hi = N3.frac (4565327485753255385693464711538148946166018452929419632454055857057909247206231337745505432450044771306898557642369388541560654737708833939347735213943661918832415098027812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_061cea0b61d1dcd6
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4565327485750573287987009745632254989194994981794188554198686045548382137301364777790452363634821647525738650771864128628363060123512837039825847529436708651570271147356936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4565327485750573287987009745632254989194994981794188554198686045548382137301364777790452363634821647525738650771864128628363060123512837039825847529436708651570271147356936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082F01AtanShifted.hi) = q11EdgeS001G010082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4565327485753255385693464711538148946166018452929419632454055857057909247206231337745505432450044771306898557642369388541560654737708833939347735213943661918832415098027812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4565327485753255385693464711538148946166018452929419632454055857057909247206231337745505432450044771306898557642369388541560654737708833939347735213943661918832415098027812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082F01AtanShifted.lo) = q11EdgeS001G010082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G010082F01AtanValue_exact : atanI q11EdgeS001G010082F01AtanArgument = q11EdgeS001G010082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G010082F01AtanArgument q11EdgeS001G010082F01AtanMagnitude q11EdgeS001G010082F01AtanPositive q11EdgeS001G010082F01AtanValue
    q11EdgeS001G010082F01AtanMagnitude_exact q11EdgeS001G010082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F01AtanArgument = N3.frac (1221383456160815922949) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (0 : Int) * 27732183387500000000 ≤ (1221383456160815922949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221383456160815922949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G010082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082F01AtanPositive.lo = N3.frac (4565327485750573287987009745632254989194994981794188554198686045548382137301364777790452363634821647525738650771864128628363060123512837039825847529436708651570271147356936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ebc1ce0c970d5fd
  have hBridge10 : q11EdgeS001G010082F01AtanPositive.hi = N3.frac (4565327485753255385693464711538148946166018452929419632454055857057909247206231337745505432450044771306898557642369388541560654737708833939347735213943661918832415098027812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_061cea0b61d1dcd6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1702148098553 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4565327485750573287987009745632254989194994981794188554198686045548382137301364777790452363634821647525738650771864128628363060123512837039825847529436708651570271147356936807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2479776422296120947529769991539489022913603381578210379045167078362487291743159454895007787204336311231052225098516397233733508525151439803441555212860012480112748749737951232 rfl
  have hInt13 : (4565327485750573287987009745632254989194994981794188554198686045548382137301364777790452363634821647525738650771864128628363060123512837039825847529436708651570271147356936807 : Int) * 1099511627776 < ((1702148098553 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 469221176357513263165112606332495053318369437701986689800330115155319645437811851599330238972070743946181588632002470738470317897036710798302115292408825919887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G010082F01AtanPositive.lo) = N3.frac (1702148098553) 1099511627776 := root129_rdn_cert (1702148098553 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1702148098555 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4565327485753255385693464711538148946166018452929419632454055857057909247206231337745505432450044771306898557642369388541560654737708833939347735213943661918832415098027812249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2479776438721062522462934455319224159281304036763312975890122228345364194812085237890790358286594460591622782097845248643940950599323133334185607585352640185878453218101428223 rfl
  have hInt17 : (4565327485753255385693464711538148946166018452929419632454055857057909247206231337745505432450044771306898557642369388541560654737708833939347735213943661918832415098027812249 : Int) * 1099511627776 ≤ (1702148098555 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 469221159932571688231948142552759916950668782516884092955374965172442742368886068603547667889812594585611031632673619328262875822865017267558062919916198214121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G010082F01AtanPositive.hi) = N3.frac (1702148098555) 1099511627776 := root129_rup_cert (1702148098555 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G010082F01AtanValue.lo = N3.frac (1702148098553) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G010082F01AtanValue.hi = N3.frac (1702148098555) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702148098553 : Int) * 1099511627776 = (1702148098553 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G010082F01AtanPositive.lo) = q11EdgeS001G010082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702148098555 : Int) * 1099511627776 = (1702148098555 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G010082F01AtanPositive.hi) = q11EdgeS001G010082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G010082F01 : EV := ⟨⟨((851838082221 : Rat) / 549755813888), ((1703676164447 : Rat) / 1099511627776)⟩, ⟨((23397127939 : Rat) / 17179869184), ((1497416188097 : Rat) / 1099511627776)⟩, ⟨((1702148098553 : Rat) / 1099511627776), ((1702148098555 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G010082F01AtU_exact : edge q11EdgeS001G010082F01U q11EdgeS001G010082Y = q11EdgeS001G010082F01 := by
  refine q11Edge082_exact q11EdgeS001G010082F01U q11EdgeS001G010082Y q11EdgeS001G010082F01LogArgument q11EdgeS001G010082F01AtanArgument q11EdgeS001G010082F01LogValue q11EdgeS001G010082F01AtanValue q11EdgeS001G010082F01
    q11EdgeS001G010082F01LogArgument_exact q11EdgeS001G010082F01AtanArgument_exact q11EdgeS001G010082F01LogValue_exact q11EdgeS001G010082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F01U = N3.frac (1221383456160815922949) (312969296311169005000) := rfl
  have hBridge5 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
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
  have hInt17 : 0 < (312969296311169005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312969296311169004999 rfl
  have hInt18 : (0 : Int) * 312969296311169005000 ≤ (1221383456160815922949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221383456160815922949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G010082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62593859262233801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62593859262233800 rfl
  have hInt22 : (0 : Int) * 62593859262233801 ≤ (5546436677500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5546436677500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G010082F01LogValue.lo = N3.frac (23397127939) (8589934592) := rfl
  have hBridge25 : q11EdgeS001G010082F01LogValue.hi = N3.frac (1497416188097) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (23397127939 : Int) * (17179869184 : Int) = (23397127939 : Int) * 2 * 8589934592 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F01LogValue.lo) = N3.frac (23397127939) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1497416188097 : Int) * (1099511627776 : Int) = (1497416188097 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F01LogValue.hi) = N3.frac (1497416188097) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G010082F01AtanValue.lo = N3.frac (1702148098553) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G010082F01AtanValue.hi = N3.frac (1702148098555) (1099511627776) := rfl
  have hInt38 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((23397127939 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (6217258755 : Int) * 17179869184 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F01LogValue.lo) - (1 : Rat)) = N3.frac (6217258755) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1075354313846883452803088384000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1221383456160815922949 : Int) * (6217258755 : Int) * (1075354313846883452803088384000 : Int) = (1518731397205598296979615133699 : Int) * 312969296311169005000 * 17179869184 := rfl
  have hBridge47 : (q11EdgeS001G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F01LogValue.lo) - (1 : Rat))) = N3.frac (1518731397205598296979615133699) (1075354313846883452803088384000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2150708627693766905606176768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5546436677500000 : Int) * (1702148098553 : Int) * (2150708627693766905606176768 : Int) = (295026770135976371176796875 : Int) * 62593859262233801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G010082Y * q11EdgeS001G010082F01AtanValue.lo) = N3.frac (295026770135976371176796875) (2150708627693766905606176768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1075354313846883452803088384000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2150708627693766905606176768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1075354313846883452803088384000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1518731397205598296979615133699 : Int) * 2150708627693766905606176768 + (295026770135976371176796875 : Int) * 1075354313846883452803088384000) * (1075354313846883452803088384000 : Int) = (1666244782273586482568013571199 : Int) * 1075354313846883452803088384000 * 2150708627693766905606176768 := rfl
  have hBridge57 : ((q11EdgeS001G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F01AtanValue.lo)) = N3.frac (1666244782273586482568013571199) (1075354313846883452803088384000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1497416188097 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (397904560321 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F01LogValue.hi) - (1 : Rat)) = N3.frac (397904560321) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344113380431002704896988282880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1221383456160815922949 : Int) * (397904560321 : Int) * (344113380431002704896988282880000 : Int) = (485994047107012838489637658706629 : Int) * 312969296311169005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F01LogValue.hi) - (1 : Rat))) = N3.frac (485994047107012838489637658706629) (344113380431002704896988282880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2150708627693766905606176768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5546436677500000 : Int) * (1702148098555 : Int) * (2150708627693766905606176768 : Int) = (295026770136323023469140625 : Int) * 62593859262233801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G010082Y * q11EdgeS001G010082F01AtanValue.hi) = N3.frac (295026770136323023469140625) (2150708627693766905606176768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344113380431002704896988282880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2150708627693766905606176768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344113380431002704896988282880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((485994047107012838489637658706629 : Int) * 2150708627693766905606176768 + (295026770136323023469140625 : Int) * 344113380431002704896988282880000) * (344113380431002704896988282880000 : Int) = (533198330328824522244700158706629 : Int) * 344113380431002704896988282880000 * 2150708627693766905606176768 := rfl
  have hBridge77 : ((q11EdgeS001G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F01AtanValue.hi)) = N3.frac (533198330328824522244700158706629) (344113380431002704896988282880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1075354313846883452803088384000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1703676164442 : Int) * 1075354313846883452803088384000 ≤ (1666244782273586482568013571199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80692670903698754827320295424 rfl
  have hInt80 : (1666244782273586482568013571199 : Int) * 1099511627776 < ((1703676164442 : Int)+1) * 1075354313846883452803088384000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 994661642943184697975768088575 rfl
  have hBridge81 : (rdn ((q11EdgeS001G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F01AtanValue.lo))) = N3.frac (1703676164442) 1099511627776 := root129_rdn_cert (1703676164442 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344113380431002704896988282880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1703676164447 : Int)-1) * 344113380431002704896988282880000 < (533198330328824522244700158706629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53277161183573574569144147247103 rfl
  have hInt84 : (533198330328824522244700158706629 : Int) * 1099511627776 ≤ (1703676164447 : Int) * 344113380431002704896988282880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 290836219247429130327844135632896 rfl
  have hBridge85 : (rup ((q11EdgeS001G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F01AtanValue.hi))) = N3.frac (1703676164447) 1099511627776 := root129_rup_cert (1703676164447 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G010082F01.g.lo = N3.frac (851838082221) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1703676164442 : Int) * 549755813888 = (851838082221 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F01AtanValue.lo))) = q11EdgeS001G010082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G010082F01.g.hi = N3.frac (1703676164447) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1703676164447 : Int) * 1099511627776 = (1703676164447 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F01AtanValue.hi))) = q11EdgeS001G010082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G010082F01.l.lo = N3.frac (23397127939) (17179869184) := rfl
  have hInt97 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (23397127939 : Int) * 17179869184 = (23397127939 : Int) * 17179869184 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F01LogValue.lo) = q11EdgeS001G010082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G010082F01.l.hi = N3.frac (1497416188097) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1497416188097 : Int) * 1099511627776 = (1497416188097 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F01LogValue.hi) = q11EdgeS001G010082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G010082F01.a.lo = N3.frac (1702148098553) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1702148098553 : Int) * 1099511627776 = (1702148098553 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G010082F01AtanValue.lo = q11EdgeS001G010082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G010082F01.a.hi = N3.frac (1702148098555) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1702148098555 : Int) * 1099511627776 = (1702148098555 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G010082F01AtanValue.hi = q11EdgeS001G010082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G010082F01_exact : edge (q11EdgeS001G010082X + frequencyEdge 1) q11EdgeS001G010082Y = q11EdgeS001G010082F01 := by
  rw [q11EdgeS001G010082F01U_exact]
  exact q11EdgeS001G010082F01AtU_exact

end Li2Lean.P0.Q11Data
end
