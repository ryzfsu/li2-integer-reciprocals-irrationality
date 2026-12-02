/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G024.Coordinates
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
def q11EdgeS002G024082F03U : Rat := ((296400597787457806701 : Rat) / 50322585762570245000)
def q11EdgeS002G024082F03LogArgument : Rat := ((87937897968637068747288798328349480503401 : Rat) / 2532362637831237526480028559360025000000)
def q11EdgeS002G024082F03AtanArgument : Rat := ((98800199262485935567 : Rat) / 3065644755000000000)
theorem q11EdgeS002G024082F03U_exact : q11EdgeS002G024082X + frequencyEdge 3 = q11EdgeS002G024082F03U := by
  have hBridge1 : q11EdgeS002G024082X = N3.frac (120271547618461949201) (50322585762570245000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120271547618461949201 : Int) * 2 + (7 : Int) * 50322585762570245000) * (50322585762570245000 : Int) = (296400597787457806701 : Int) * 50322585762570245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G024082X + frequencyEdge 3) = N3.frac (296400597787457806701) (50322585762570245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G024082F03U = N3.frac (296400597787457806701) (50322585762570245000) := rfl
  have hInt9 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (296400597787457806701 : Int) * 50322585762570245000 = (296400597787457806701 : Int) * 50322585762570245000 := rfl
  have hBridge12 : (q11EdgeS002G024082X + frequencyEdge 3) = q11EdgeS002G024082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G024082F03LogArgument_exact : q11EdgeS002G024082F03U ^ 2 + q11EdgeS002G024082Y ^ 2 = q11EdgeS002G024082F03LogArgument := by
  have hBridge1 : q11EdgeS002G024082F03U = N3.frac (296400597787457806701) (50322585762570245000) := rfl
  have hInt2 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296400597787457806701 : Int) * (296400597787457806701 : Int) * (2532362637831237526480028559360025000000 : Int) = (87853314368762337657063798328349480503401 : Int) * 50322585762570245000 * 50322585762570245000 := rfl
  have hBridge6 : (q11EdgeS002G024082F03U * q11EdgeS002G024082F03U) = N3.frac (87853314368762337657063798328349480503401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F03U ^ 2) = (q11EdgeS002G024082F03U * q11EdgeS002G024082F03U) := pow_two q11EdgeS002G024082F03U
  have hBridge8 : (q11EdgeS002G024082F03U ^ 2) = N3.frac (87853314368762337657063798328349480503401) (2532362637831237526480028559360025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt10 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101294505513249501059201142374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1839386853000000 : Int) * (1839386853000000 : Int) * (101294505513249501059201142374401 : Int) = (3383343994989243609000000000000 : Int) * 10064517152514049 * 10064517152514049 := rfl
  have hBridge14 : (q11EdgeS002G024082Y * q11EdgeS002G024082Y) = N3.frac (3383343994989243609000000000000) (101294505513249501059201142374401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G024082Y ^ 2) = (q11EdgeS002G024082Y * q11EdgeS002G024082Y) := pow_two q11EdgeS002G024082Y
  have hBridge16 : (q11EdgeS002G024082Y ^ 2) = N3.frac (3383343994989243609000000000000) (101294505513249501059201142374401) := hBridge15.trans hBridge14
  have hInt17 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101294505513249501059201142374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((87853314368762337657063798328349480503401 : Int) * 101294505513249501059201142374401 + (3383343994989243609000000000000 : Int) * 2532362637831237526480028559360025000000) * (2532362637831237526480028559360025000000 : Int) = (87937897968637068747288798328349480503401 : Int) * 2532362637831237526480028559360025000000 * 101294505513249501059201142374401 := rfl
  have hBridge21 : ((q11EdgeS002G024082F03U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = N3.frac (87937897968637068747288798328349480503401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G024082F03LogArgument = N3.frac (87937897968637068747288798328349480503401) (2532362637831237526480028559360025000000) := rfl
  have hInt23 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87937897968637068747288798328349480503401 : Int) * 2532362637831237526480028559360025000000 = (87937897968637068747288798328349480503401 : Int) * 2532362637831237526480028559360025000000 := rfl
  have hBridge26 : ((q11EdgeS002G024082F03U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = q11EdgeS002G024082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G024082F03AtanArgument_exact : q11EdgeS002G024082F03U / q11EdgeS002G024082Y = q11EdgeS002G024082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G024082F03U = N3.frac (296400597787457806701) (50322585762570245000) := rfl
  have hBridge2 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3065644755000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1839386853000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (296400597787457806701 : Int) * 10064517152514049 * (3065644755000000000 : Int) = (98800199262485935567 : Int) * 50322585762570245000 * (1839386853000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G024082F03U / q11EdgeS002G024082Y) = N3.frac (98800199262485935567) (3065644755000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G024082F03AtanArgument = N3.frac (98800199262485935567) (3065644755000000000) := rfl
  have hInt10 : (3065644755000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3065644755000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98800199262485935567 : Int) * 3065644755000000000 = (98800199262485935567 : Int) * 3065644755000000000 := rfl
  have hBridge13 : (q11EdgeS002G024082F03U / q11EdgeS002G024082Y) = q11EdgeS002G024082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G024082F03LogK : Int := 5
def q11EdgeS002G024082F03LogDown : Rat := ((1193163696895 : Rat) / 1099511627776)
def q11EdgeS002G024082F03LogUp : Rat := ((4660795691 : Rat) / 4294967296)
def q11EdgeS002G024082F03LogY : Rat := ((93652069119 : Rat) / 2292675324671)
theorem q11EdgeS002G024082F03LogK_exact : logRed q11EdgeS002G024082F03LogArgument = q11EdgeS002G024082F03LogK := by
  have hBridge1 : q11EdgeS002G024082F03LogArgument = N3.frac (87937897968637068747288798328349480503401) (2532362637831237526480028559360025000000) := rfl
  have hInt2 : (2532362637831237526480028559360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1052398521699942208110970297118447943399 : Int) * 87937897968637068747288798328349480503401 + (36545205825201983313491236710349457287027 : Int) * 2532362637831237526480028559360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G024082F03LogArgument.num = (87937897968637068747288798328349480503401 : Int) ∧ q11EdgeS002G024082F03LogArgument.den = (2532362637831237526480028559360025000000 : Nat) := N3.canonical hInt2 (-1052398521699942208110970297118447943399) (36545205825201983313491236710349457287027) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 87937897968637068747288798328349480503401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (87937897968637068747288798328349480503401 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 87937897968637068747288798328349480503401 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2532362637831237526480028559360025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2532362637831237526480028559360025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2532362637831237526480028559360025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (162071208821199201694721827799041600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87937897968637068747288798328349480503401 : Int) * 1 * (162071208821199201694721827799041600000000 : Int) = (87937897968637068747288798328349480503401 : Int) * 2532362637831237526480028559360025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS002G024082F03LogArgument / pow2z (6 : Int)) = N3.frac (87937897968637068747288798328349480503401) (162071208821199201694721827799041600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (162071208821199201694721827799041600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162071208821199201694721827799041599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (87937897968637068747288798328349480503401 : Int) * 3 ≤ (4 : Int) * 162071208821199201694721827799041600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384471141378885600537020916211117958489797 rfl
  have hBridge42 : (q11EdgeS002G024082F03LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (162071208821199201694721827799041600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162071208821199201694721827799041599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (87937897968637068747288798328349480503401 : Int) * 3 < (2 : Int) * 162071208821199201694721827799041600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60328723736487197147577260613034758489796 rfl
  have hBridge46 : (q11EdgeS002G024082F03LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 130 = 6 := rfl
  have he : (Nat.log2 q11EdgeS002G024082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G024082F03LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 87937897968637068747288798328349480503401 : Int) - (Nat.log2 2532362637831237526480028559360025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS002G024082F03LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS002G024082F03LogDown_exact : rdn (q11EdgeS002G024082F03LogArgument / pow2z q11EdgeS002G024082F03LogK) = q11EdgeS002G024082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G024082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G024082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F03LogArgument = N3.frac (87937897968637068747288798328349480503401) (2532362637831237526480028559360025000000) := rfl
  have hInt10 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81035604410599600847360913899520800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87937897968637068747288798328349480503401 : Int) * 1 * (81035604410599600847360913899520800000000 : Int) = (87937897968637068747288798328349480503401 : Int) * 2532362637831237526480028559360025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F03LogArgument / pow2z q11EdgeS002G024082F03LogK) = N3.frac (87937897968637068747288798328349480503401) (81035604410599600847360913899520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (81035604410599600847360913899520800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1193163696895 : Int) * 81035604410599600847360913899520800000000 ≤ (87937897968637068747288798328349480503401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24159983856201204096496738750493414066176 rfl
  have hInt18 : (87937897968637068747288798328349480503401 : Int) * 1099511627776 < ((1193163696895 : Int)+1) * 81035604410599600847360913899520800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56875620554398396750864175149027385933823 rfl
  have hBridge19 : (rdn (q11EdgeS002G024082F03LogArgument / pow2z q11EdgeS002G024082F03LogK)) = N3.frac (1193163696895) 1099511627776 := root129_rdn_cert (1193163696895 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082F03LogDown = N3.frac (1193163696895) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193163696895 : Int) * 1099511627776 = (1193163696895 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G024082F03LogArgument / pow2z q11EdgeS002G024082F03LogK)) = q11EdgeS002G024082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082F03LogUp_exact : rup (q11EdgeS002G024082F03LogArgument / pow2z q11EdgeS002G024082F03LogK) = q11EdgeS002G024082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G024082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G024082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F03LogArgument = N3.frac (87937897968637068747288798328349480503401) (2532362637831237526480028559360025000000) := rfl
  have hInt10 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81035604410599600847360913899520800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87937897968637068747288798328349480503401 : Int) * 1 * (81035604410599600847360913899520800000000 : Int) = (87937897968637068747288798328349480503401 : Int) * 2532362637831237526480028559360025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F03LogArgument / pow2z q11EdgeS002G024082F03LogK) = N3.frac (87937897968637068747288798328349480503401) (81035604410599600847360913899520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (81035604410599600847360913899520800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1193163696896 : Int)-1) * 81035604410599600847360913899520800000000 < (87937897968637068747288798328349480503401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24159983856201204096496738750493414066175 rfl
  have hInt18 : (87937897968637068747288798328349480503401 : Int) * 1099511627776 ≤ (1193163696896 : Int) * 81035604410599600847360913899520800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56875620554398396750864175149027385933824 rfl
  have hBridge19 : (rup (q11EdgeS002G024082F03LogArgument / pow2z q11EdgeS002G024082F03LogK)) = N3.frac (1193163696896) 1099511627776 := root129_rup_cert (1193163696896 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082F03LogUp = N3.frac (4660795691) (4294967296) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193163696896 : Int) * 4294967296 = (4660795691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G024082F03LogArgument / pow2z q11EdgeS002G024082F03LogK)) = q11EdgeS002G024082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082F03LogY_exact : logCoordinate q11EdgeS002G024082F03LogDown = q11EdgeS002G024082F03LogY := by
  have hBridge1 : q11EdgeS002G024082F03LogDown = N3.frac (1193163696895) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1193163696895 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (93652069119 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G024082F03LogDown - (1 : Rat)) = N3.frac (93652069119) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1193163696895 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2292675324671 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G024082F03LogDown + (1 : Rat)) = N3.frac (2292675324671) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93652069119 : Int) * 1099511627776 * (2292675324671 : Int) = (93652069119 : Int) * 1099511627776 * (2292675324671 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G024082F03LogDown - (1 : Rat)) / (q11EdgeS002G024082F03LogDown + (1 : Rat))) = N3.frac (93652069119) (2292675324671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G024082F03LogDown = ((q11EdgeS002G024082F03LogDown - (1 : Rat)) / (q11EdgeS002G024082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G024082F03LogDown = N3.frac (93652069119) (2292675324671) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G024082F03LogY = N3.frac (93652069119) (2292675324671) := rfl
  have hInt23 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93652069119 : Int) * 2292675324671 = (93652069119 : Int) * 2292675324671 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G024082F03LogDown = q11EdgeS002G024082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G024082F03LogH0 : Rat := ((220815718945849594089280837790327885361124017340870447616381962904328057249074101119284436988395473835678546557000372658647956 : Rat) / 220692847281819418442029395465991117406720358555806731662702122957100964774416881375562570666002459583980179727017781128896055)
def q11EdgeS002G024082F03LogH1 : Rat := ((42027953264648322441775536811857355516472137293022657697007395918411620805644287342952573454110784023 : Rat) / 125957606340283641307908304294332740118449738057316799456251818649954900000908560935670358329107302565)
def q11EdgeS002G024082F03LogH2 : Rat := ((1599432821005562789131231946663351577345781741635664270020463813440334913696 : Rat) / 7987631674207584352452125460996239730301885297225852459294578810324003033655)
def q11EdgeS002G024082F03LogH3 : Rat := ((304317508430475881487478337009339809904653478843191 : Rat) / 2127457791471828984089477793094974993678223761884237)
def q11EdgeS002G024082F03LogH4 : Rat := ((57898897978360457454766100 : Rat) / 520379654291172250864565859)
def q11EdgeS002G024082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082F03LogP1 : Rat := ((8770710050269953436161 : Rat) / 5256360144355275261258241)
def q11EdgeS002G024082F03LogP2 : Rat := ((76925354785906369131211507093795131102417921 : Rat) / 27629321967166610182980231079155519398418490414081)
def q11EdgeS002G024082F03LogP3 : Rat := ((674689982341330853950485984784981055613877861578075251789415841281 : Rat) / 145229666803774260953675008381749813278216096313197317441719614733163691521)
def q11EdgeS002G024082F03LogP4 : Rat := ((5917510208937567930195056305131482566480825080723588838496878134953659644374732541962241 : Rat) / 763379432365355401866110935117168121929998412468586663371223143333060000005506429913153686843074561)
def q11EdgeS002G024082F03LogP5 : Rat := ((51900766262103779082339972311611072753778277883516207749732118963063298057998902173351310183250103079465996801 : Rat) / 4012597223305807608036898099381656680122188337378304212049129508310926632262125115919319466654590174254185085945777838707201)
def q11EdgeS002G024082F03LogP6 : Rat := ((455206572271745339532302787790230278370765324632346143458639691380110970104783019730081300318160897811588082688957843527388983720961 : Rat) / 21091656119935291561451188451283900950480906444382166086707036040485935998442524401844190289541419737121924710359140284400260486471384352700047293441)
theorem q11EdgeS002G024082F03LogH6_exact : hsum (q11EdgeS002G024082F03LogY ^ 2) 6 0 = q11EdgeS002G024082F03LogH6 := by
  have hBridge1 : q11EdgeS002G024082F03LogY = N3.frac (93652069119) (2292675324671) := rfl
  have hInt2 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93652069119 : Int) * (93652069119 : Int) * (5256360144355275261258241 : Int) = (8770710050269953436161 : Int) * 2292675324671 * 2292675324671 := rfl
  have hBridge6 : (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) = N3.frac (8770710050269953436161) (5256360144355275261258241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F03LogY ^ 2) = (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) := pow_two q11EdgeS002G024082F03LogY
  have hBridge8 : (q11EdgeS002G024082F03LogY ^ 2) = N3.frac (8770710050269953436161) (5256360144355275261258241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G024082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G024082F03LogH5_exact : hsum (q11EdgeS002G024082F03LogY ^ 2) 5 1 = q11EdgeS002G024082F03LogH5 := by
  have hBridge1 : q11EdgeS002G024082F03LogY = N3.frac (93652069119) (2292675324671) := rfl
  have hInt2 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93652069119 : Int) * (93652069119 : Int) * (5256360144355275261258241 : Int) = (8770710050269953436161 : Int) * 2292675324671 * 2292675324671 := rfl
  have hBridge6 : (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) = N3.frac (8770710050269953436161) (5256360144355275261258241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F03LogY ^ 2) = (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) := pow_two q11EdgeS002G024082F03LogY
  have hBridge8 : (q11EdgeS002G024082F03LogY ^ 2) = N3.frac (8770710050269953436161) (5256360144355275261258241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8770710050269953436161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5256360144355275261258241 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G024082F03LogY ^ 2) * q11EdgeS002G024082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082F03LogY ^ 2) * q11EdgeS002G024082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082F03LogY ^ 2) * q11EdgeS002G024082F03LogH6)) = q11EdgeS002G024082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F03LogY ^ 2) 5 0 q11EdgeS002G024082F03LogH6 q11EdgeS002G024082F03LogH5 q11EdgeS002G024082F03LogH6_exact hBridge32
theorem q11EdgeS002G024082F03LogH4_exact : hsum (q11EdgeS002G024082F03LogY ^ 2) 4 2 = q11EdgeS002G024082F03LogH4 := by
  have hBridge1 : q11EdgeS002G024082F03LogY = N3.frac (93652069119) (2292675324671) := rfl
  have hInt2 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93652069119 : Int) * (93652069119 : Int) * (5256360144355275261258241 : Int) = (8770710050269953436161 : Int) * 2292675324671 * 2292675324671 := rfl
  have hBridge6 : (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) = N3.frac (8770710050269953436161) (5256360144355275261258241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F03LogY ^ 2) = (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) := pow_two q11EdgeS002G024082F03LogY
  have hBridge8 : (q11EdgeS002G024082F03LogY ^ 2) = N3.frac (8770710050269953436161) (5256360144355275261258241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F03LogH4 = N3.frac (57898897978360457454766100) (520379654291172250864565859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57819961587908027873840651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8770710050269953436161 : Int) * (1 : Int) * (57819961587908027873840651 : Int) = (8770710050269953436161 : Int) * 5256360144355275261258241 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G024082F03LogY ^ 2) * q11EdgeS002G024082F03LogH5) = N3.frac (8770710050269953436161) (57819961587908027873840651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57819961587908027873840651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (520379654291172250864565859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57819961587908027873840651 + (8770710050269953436161 : Int) * 9) * (520379654291172250864565859 : Int) = (57898897978360457454766100 : Int) * 9 * 57819961587908027873840651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082F03LogY ^ 2) * q11EdgeS002G024082F03LogH5)) = N3.frac (57898897978360457454766100) (520379654291172250864565859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (520379654291172250864565859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (520379654291172250864565859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57898897978360457454766100 : Int) * 520379654291172250864565859 = (57898897978360457454766100 : Int) * 520379654291172250864565859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082F03LogY ^ 2) * q11EdgeS002G024082F03LogH5)) = q11EdgeS002G024082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F03LogY ^ 2) 4 1 q11EdgeS002G024082F03LogH5 q11EdgeS002G024082F03LogH4 q11EdgeS002G024082F03LogH5_exact hBridge32
theorem q11EdgeS002G024082F03LogH3_exact : hsum (q11EdgeS002G024082F03LogY ^ 2) 3 3 = q11EdgeS002G024082F03LogH3 := by
  have hBridge1 : q11EdgeS002G024082F03LogY = N3.frac (93652069119) (2292675324671) := rfl
  have hInt2 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93652069119 : Int) * (93652069119 : Int) * (5256360144355275261258241 : Int) = (8770710050269953436161 : Int) * 2292675324671 * 2292675324671 := rfl
  have hBridge6 : (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) = N3.frac (8770710050269953436161) (5256360144355275261258241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F03LogY ^ 2) = (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) := pow_two q11EdgeS002G024082F03LogY
  have hBridge8 : (q11EdgeS002G024082F03LogY ^ 2) = N3.frac (8770710050269953436161) (5256360144355275261258241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F03LogH3 = N3.frac (304317508430475881487478337009339809904653478843191) (2127457791471828984089477793094974993678223761884237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F03LogH4 = N3.frac (57898897978360457454766100) (520379654291172250864565859) := rfl
  have hInt19 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (520379654291172250864565859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (303922541638832712012782541870710713382603394554891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8770710050269953436161 : Int) * (57898897978360457454766100 : Int) * (303922541638832712012782541870710713382603394554891 : Int) = (56423827377595639242256448375585217435726326900 : Int) * 5256360144355275261258241 * 520379654291172250864565859 := rfl
  have hBridge23 : ((q11EdgeS002G024082F03LogY ^ 2) * q11EdgeS002G024082F03LogH4) = N3.frac (56423827377595639242256448375585217435726326900) (303922541638832712012782541870710713382603394554891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (303922541638832712012782541870710713382603394554891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2127457791471828984089477793094974993678223761884237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 303922541638832712012782541870710713382603394554891 + (56423827377595639242256448375585217435726326900 : Int) * 7) * (2127457791471828984089477793094974993678223761884237 : Int) = (304317508430475881487478337009339809904653478843191 : Int) * 7 * 303922541638832712012782541870710713382603394554891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082F03LogY ^ 2) * q11EdgeS002G024082F03LogH4)) = N3.frac (304317508430475881487478337009339809904653478843191) (2127457791471828984089477793094974993678223761884237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2127457791471828984089477793094974993678223761884237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2127457791471828984089477793094974993678223761884237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304317508430475881487478337009339809904653478843191 : Int) * 2127457791471828984089477793094974993678223761884237 = (304317508430475881487478337009339809904653478843191 : Int) * 2127457791471828984089477793094974993678223761884237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082F03LogY ^ 2) * q11EdgeS002G024082F03LogH4)) = q11EdgeS002G024082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F03LogY ^ 2) 3 2 q11EdgeS002G024082F03LogH4 q11EdgeS002G024082F03LogH3 q11EdgeS002G024082F03LogH4_exact hBridge32
theorem q11EdgeS002G024082F03LogH2_exact : hsum (q11EdgeS002G024082F03LogY ^ 2) 2 4 = q11EdgeS002G024082F03LogH2 := by
  have hBridge1 : q11EdgeS002G024082F03LogY = N3.frac (93652069119) (2292675324671) := rfl
  have hInt2 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93652069119 : Int) * (93652069119 : Int) * (5256360144355275261258241 : Int) = (8770710050269953436161 : Int) * 2292675324671 * 2292675324671 := rfl
  have hBridge6 : (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) = N3.frac (8770710050269953436161) (5256360144355275261258241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F03LogY ^ 2) = (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) := pow_two q11EdgeS002G024082F03LogY
  have hBridge8 : (q11EdgeS002G024082F03LogY ^ 2) = N3.frac (8770710050269953436161) (5256360144355275261258241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F03LogH2 = N3.frac (1599432821005562789131231946663351577345781741635664270020463813440334913696) (7987631674207584352452125460996239730301885297225852459294578810324003033655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F03LogH3 = N3.frac (304317508430475881487478337009339809904653478843191) (2127457791471828984089477793094974993678223761884237) := rfl
  have hInt19 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2127457791471828984089477793094974993678223761884237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1597526334841516870490425092199247946060377059445170491858915762064800606731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8770710050269953436161 : Int) * (304317508430475881487478337009339809904653478843191 : Int) * (1597526334841516870490425092199247946060377059445170491858915762064800606731 : Int) = (381297232809183728161370892820726257080936438098755632309610275106861393 : Int) * 5256360144355275261258241 * 2127457791471828984089477793094974993678223761884237 := rfl
  have hBridge23 : ((q11EdgeS002G024082F03LogY ^ 2) * q11EdgeS002G024082F03LogH3) = N3.frac (381297232809183728161370892820726257080936438098755632309610275106861393) (1597526334841516870490425092199247946060377059445170491858915762064800606731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1597526334841516870490425092199247946060377059445170491858915762064800606731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7987631674207584352452125460996239730301885297225852459294578810324003033655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1597526334841516870490425092199247946060377059445170491858915762064800606731 + (381297232809183728161370892820726257080936438098755632309610275106861393 : Int) * 5) * (7987631674207584352452125460996239730301885297225852459294578810324003033655 : Int) = (1599432821005562789131231946663351577345781741635664270020463813440334913696 : Int) * 5 * 1597526334841516870490425092199247946060377059445170491858915762064800606731 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082F03LogY ^ 2) * q11EdgeS002G024082F03LogH3)) = N3.frac (1599432821005562789131231946663351577345781741635664270020463813440334913696) (7987631674207584352452125460996239730301885297225852459294578810324003033655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7987631674207584352452125460996239730301885297225852459294578810324003033655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7987631674207584352452125460996239730301885297225852459294578810324003033655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1599432821005562789131231946663351577345781741635664270020463813440334913696 : Int) * 7987631674207584352452125460996239730301885297225852459294578810324003033655 = (1599432821005562789131231946663351577345781741635664270020463813440334913696 : Int) * 7987631674207584352452125460996239730301885297225852459294578810324003033655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082F03LogY ^ 2) * q11EdgeS002G024082F03LogH3)) = q11EdgeS002G024082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F03LogY ^ 2) 2 3 q11EdgeS002G024082F03LogH3 q11EdgeS002G024082F03LogH2 q11EdgeS002G024082F03LogH3_exact hBridge32
theorem q11EdgeS002G024082F03LogH1_exact : hsum (q11EdgeS002G024082F03LogY ^ 2) 1 5 = q11EdgeS002G024082F03LogH1 := by
  have hBridge1 : q11EdgeS002G024082F03LogY = N3.frac (93652069119) (2292675324671) := rfl
  have hInt2 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93652069119 : Int) * (93652069119 : Int) * (5256360144355275261258241 : Int) = (8770710050269953436161 : Int) * 2292675324671 * 2292675324671 := rfl
  have hBridge6 : (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) = N3.frac (8770710050269953436161) (5256360144355275261258241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F03LogY ^ 2) = (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) := pow_two q11EdgeS002G024082F03LogY
  have hBridge8 : (q11EdgeS002G024082F03LogY ^ 2) = N3.frac (8770710050269953436161) (5256360144355275261258241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F03LogH1 = N3.frac (42027953264648322441775536811857355516472137293022657697007395918411620805644287342952573454110784023) (125957606340283641307908304294332740118449738057316799456251818649954900000908560935670358329107302565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F03LogH2 = N3.frac (1599432821005562789131231946663351577345781741635664270020463813440334913696) (7987631674207584352452125460996239730301885297225852459294578810324003033655) := rfl
  have hInt19 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7987631674207584352452125460996239730301885297225852459294578810324003033655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41985868780094547102636101431444246706149912685772266485417272883318300000302853645223452776369100855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8770710050269953436161 : Int) * (1599432821005562789131231946663351577345781741635664270020463813440334913696 : Int) * (41985868780094547102636101431444246706149912685772266485417272883318300000302853645223452776369100855 : Int) = (14028161517925113046478460137702936774074869083463737196707678364440268447144565909706892580561056 : Int) * 5256360144355275261258241 * 7987631674207584352452125460996239730301885297225852459294578810324003033655 := rfl
  have hBridge23 : ((q11EdgeS002G024082F03LogY ^ 2) * q11EdgeS002G024082F03LogH2) = N3.frac (14028161517925113046478460137702936774074869083463737196707678364440268447144565909706892580561056) (41985868780094547102636101431444246706149912685772266485417272883318300000302853645223452776369100855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41985868780094547102636101431444246706149912685772266485417272883318300000302853645223452776369100855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125957606340283641307908304294332740118449738057316799456251818649954900000908560935670358329107302565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41985868780094547102636101431444246706149912685772266485417272883318300000302853645223452776369100855 + (14028161517925113046478460137702936774074869083463737196707678364440268447144565909706892580561056 : Int) * 3) * (125957606340283641307908304294332740118449738057316799456251818649954900000908560935670358329107302565 : Int) = (42027953264648322441775536811857355516472137293022657697007395918411620805644287342952573454110784023 : Int) * 3 * 41985868780094547102636101431444246706149912685772266485417272883318300000302853645223452776369100855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082F03LogY ^ 2) * q11EdgeS002G024082F03LogH2)) = N3.frac (42027953264648322441775536811857355516472137293022657697007395918411620805644287342952573454110784023) (125957606340283641307908304294332740118449738057316799456251818649954900000908560935670358329107302565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125957606340283641307908304294332740118449738057316799456251818649954900000908560935670358329107302565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125957606340283641307908304294332740118449738057316799456251818649954900000908560935670358329107302565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42027953264648322441775536811857355516472137293022657697007395918411620805644287342952573454110784023 : Int) * 125957606340283641307908304294332740118449738057316799456251818649954900000908560935670358329107302565 = (42027953264648322441775536811857355516472137293022657697007395918411620805644287342952573454110784023 : Int) * 125957606340283641307908304294332740118449738057316799456251818649954900000908560935670358329107302565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082F03LogY ^ 2) * q11EdgeS002G024082F03LogH2)) = q11EdgeS002G024082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F03LogY ^ 2) 1 4 q11EdgeS002G024082F03LogH2 q11EdgeS002G024082F03LogH1 q11EdgeS002G024082F03LogH2_exact hBridge32
theorem q11EdgeS002G024082F03LogH0_exact : hsum (q11EdgeS002G024082F03LogY ^ 2) 0 6 = q11EdgeS002G024082F03LogH0 := by
  have hBridge1 : q11EdgeS002G024082F03LogY = N3.frac (93652069119) (2292675324671) := rfl
  have hInt2 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93652069119 : Int) * (93652069119 : Int) * (5256360144355275261258241 : Int) = (8770710050269953436161 : Int) * 2292675324671 * 2292675324671 := rfl
  have hBridge6 : (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) = N3.frac (8770710050269953436161) (5256360144355275261258241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F03LogY ^ 2) = (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) := pow_two q11EdgeS002G024082F03LogY
  have hBridge8 : (q11EdgeS002G024082F03LogY ^ 2) = N3.frac (8770710050269953436161) (5256360144355275261258241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F03LogH0 = N3.frac (220815718945849594089280837790327885361124017340870447616381962904328057249074101119284436988395473835678546557000372658647956) (220692847281819418442029395465991117406720358555806731662702122957100964774416881375562570666002459583980179727017781128896055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F03LogH1 = N3.frac (42027953264648322441775536811857355516472137293022657697007395918411620805644287342952573454110784023) (125957606340283641307908304294332740118449738057316799456251818649954900000908560935670358329107302565) := rfl
  have hInt19 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125957606340283641307908304294332740118449738057316799456251818649954900000908560935670358329107302565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (220692847281819418442029395465991117406720358555806731662702122957100964774416881375562570666002459583980179727017781128896055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8770710050269953436161 : Int) * (42027953264648322441775536811857355516472137293022657697007395918411620805644287342952573454110784023 : Int) * (220692847281819418442029395465991117406720358555806731662702122957100964774416881375562570666002459583980179727017781128896055 : Int) = (122871664030175647251442324336767954403658785063715953679839947227092474657219743721866322393014251698366829982591529751901 : Int) * 5256360144355275261258241 * 125957606340283641307908304294332740118449738057316799456251818649954900000908560935670358329107302565 := rfl
  have hBridge23 : ((q11EdgeS002G024082F03LogY ^ 2) * q11EdgeS002G024082F03LogH1) = N3.frac (122871664030175647251442324336767954403658785063715953679839947227092474657219743721866322393014251698366829982591529751901) (220692847281819418442029395465991117406720358555806731662702122957100964774416881375562570666002459583980179727017781128896055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (220692847281819418442029395465991117406720358555806731662702122957100964774416881375562570666002459583980179727017781128896055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (220692847281819418442029395465991117406720358555806731662702122957100964774416881375562570666002459583980179727017781128896055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 220692847281819418442029395465991117406720358555806731662702122957100964774416881375562570666002459583980179727017781128896055 + (122871664030175647251442324336767954403658785063715953679839947227092474657219743721866322393014251698366829982591529751901 : Int) * 1) * (220692847281819418442029395465991117406720358555806731662702122957100964774416881375562570666002459583980179727017781128896055 : Int) = (220815718945849594089280837790327885361124017340870447616381962904328057249074101119284436988395473835678546557000372658647956 : Int) * 1 * 220692847281819418442029395465991117406720358555806731662702122957100964774416881375562570666002459583980179727017781128896055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082F03LogY ^ 2) * q11EdgeS002G024082F03LogH1)) = N3.frac (220815718945849594089280837790327885361124017340870447616381962904328057249074101119284436988395473835678546557000372658647956) (220692847281819418442029395465991117406720358555806731662702122957100964774416881375562570666002459583980179727017781128896055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (220692847281819418442029395465991117406720358555806731662702122957100964774416881375562570666002459583980179727017781128896055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (220692847281819418442029395465991117406720358555806731662702122957100964774416881375562570666002459583980179727017781128896055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (220815718945849594089280837790327885361124017340870447616381962904328057249074101119284436988395473835678546557000372658647956 : Int) * 220692847281819418442029395465991117406720358555806731662702122957100964774416881375562570666002459583980179727017781128896055 = (220815718945849594089280837790327885361124017340870447616381962904328057249074101119284436988395473835678546557000372658647956 : Int) * 220692847281819418442029395465991117406720358555806731662702122957100964774416881375562570666002459583980179727017781128896055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082F03LogY ^ 2) * q11EdgeS002G024082F03LogH1)) = q11EdgeS002G024082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F03LogY ^ 2) 0 5 q11EdgeS002G024082F03LogH1 q11EdgeS002G024082F03LogH0 q11EdgeS002G024082F03LogH1_exact hBridge32
theorem q11EdgeS002G024082F03LogP0_exact : (q11EdgeS002G024082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G024082F03LogP0 := by
  have hBridge1 : q11EdgeS002G024082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G024082F03LogP1_exact : (q11EdgeS002G024082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G024082F03LogP1 := by
  have hBridge1 : q11EdgeS002G024082F03LogP1 = N3.frac (8770710050269953436161) (5256360144355275261258241) := rfl
  have hBridge2 : q11EdgeS002G024082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082F03LogY = N3.frac (93652069119) (2292675324671) := rfl
  have hInt4 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93652069119 : Int) * (93652069119 : Int) * (5256360144355275261258241 : Int) = (8770710050269953436161 : Int) * 2292675324671 * 2292675324671 := rfl
  have hBridge8 : (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) = N3.frac (8770710050269953436161) (5256360144355275261258241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F03LogY ^ 2) = (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) := pow_two q11EdgeS002G024082F03LogY
  have hBridge10 : (q11EdgeS002G024082F03LogY ^ 2) = N3.frac (8770710050269953436161) (5256360144355275261258241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8770710050269953436161 : Int) * (5256360144355275261258241 : Int) = (8770710050269953436161 : Int) * 1 * 5256360144355275261258241 := rfl
  have hBridge15 : (q11EdgeS002G024082F03LogP0 * (q11EdgeS002G024082F03LogY ^ 2)) = N3.frac (8770710050269953436161) (5256360144355275261258241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8770710050269953436161 : Int) * 5256360144355275261258241 = (8770710050269953436161 : Int) * 5256360144355275261258241 := rfl
  have hBridge19 : (q11EdgeS002G024082F03LogP0 * (q11EdgeS002G024082F03LogY ^ 2)) = q11EdgeS002G024082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F03LogY ^ 2) 0 q11EdgeS002G024082F03LogP0 q11EdgeS002G024082F03LogP1 q11EdgeS002G024082F03LogP0_exact hBridge19
theorem q11EdgeS002G024082F03LogP2_exact : (q11EdgeS002G024082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G024082F03LogP2 := by
  have hBridge1 : q11EdgeS002G024082F03LogP2 = N3.frac (76925354785906369131211507093795131102417921) (27629321967166610182980231079155519398418490414081) := rfl
  have hBridge2 : q11EdgeS002G024082F03LogP1 = N3.frac (8770710050269953436161) (5256360144355275261258241) := rfl
  have hBridge3 : q11EdgeS002G024082F03LogY = N3.frac (93652069119) (2292675324671) := rfl
  have hInt4 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93652069119 : Int) * (93652069119 : Int) * (5256360144355275261258241 : Int) = (8770710050269953436161 : Int) * 2292675324671 * 2292675324671 := rfl
  have hBridge8 : (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) = N3.frac (8770710050269953436161) (5256360144355275261258241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F03LogY ^ 2) = (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) := pow_two q11EdgeS002G024082F03LogY
  have hBridge10 : (q11EdgeS002G024082F03LogY ^ 2) = N3.frac (8770710050269953436161) (5256360144355275261258241) := hBridge9.trans hBridge8
  have hInt11 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27629321967166610182980231079155519398418490414081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8770710050269953436161 : Int) * (8770710050269953436161 : Int) * (27629321967166610182980231079155519398418490414081 : Int) = (76925354785906369131211507093795131102417921 : Int) * 5256360144355275261258241 * 5256360144355275261258241 := rfl
  have hBridge15 : (q11EdgeS002G024082F03LogP1 * (q11EdgeS002G024082F03LogY ^ 2)) = N3.frac (76925354785906369131211507093795131102417921) (27629321967166610182980231079155519398418490414081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27629321967166610182980231079155519398418490414081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27629321967166610182980231079155519398418490414081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76925354785906369131211507093795131102417921 : Int) * 27629321967166610182980231079155519398418490414081 = (76925354785906369131211507093795131102417921 : Int) * 27629321967166610182980231079155519398418490414081 := rfl
  have hBridge19 : (q11EdgeS002G024082F03LogP1 * (q11EdgeS002G024082F03LogY ^ 2)) = q11EdgeS002G024082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F03LogY ^ 2) 1 q11EdgeS002G024082F03LogP1 q11EdgeS002G024082F03LogP2 q11EdgeS002G024082F03LogP1_exact hBridge19
theorem q11EdgeS002G024082F03LogP3_exact : (q11EdgeS002G024082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G024082F03LogP3 := by
  have hBridge1 : q11EdgeS002G024082F03LogP3 = N3.frac (674689982341330853950485984784981055613877861578075251789415841281) (145229666803774260953675008381749813278216096313197317441719614733163691521) := rfl
  have hBridge2 : q11EdgeS002G024082F03LogP2 = N3.frac (76925354785906369131211507093795131102417921) (27629321967166610182980231079155519398418490414081) := rfl
  have hBridge3 : q11EdgeS002G024082F03LogY = N3.frac (93652069119) (2292675324671) := rfl
  have hInt4 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93652069119 : Int) * (93652069119 : Int) * (5256360144355275261258241 : Int) = (8770710050269953436161 : Int) * 2292675324671 * 2292675324671 := rfl
  have hBridge8 : (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) = N3.frac (8770710050269953436161) (5256360144355275261258241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F03LogY ^ 2) = (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) := pow_two q11EdgeS002G024082F03LogY
  have hBridge10 : (q11EdgeS002G024082F03LogY ^ 2) = N3.frac (8770710050269953436161) (5256360144355275261258241) := hBridge9.trans hBridge8
  have hInt11 : (27629321967166610182980231079155519398418490414081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145229666803774260953675008381749813278216096313197317441719614733163691521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76925354785906369131211507093795131102417921 : Int) * (8770710050269953436161 : Int) * (145229666803774260953675008381749813278216096313197317441719614733163691521 : Int) = (674689982341330853950485984784981055613877861578075251789415841281 : Int) * 27629321967166610182980231079155519398418490414081 * 5256360144355275261258241 := rfl
  have hBridge15 : (q11EdgeS002G024082F03LogP2 * (q11EdgeS002G024082F03LogY ^ 2)) = N3.frac (674689982341330853950485984784981055613877861578075251789415841281) (145229666803774260953675008381749813278216096313197317441719614733163691521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145229666803774260953675008381749813278216096313197317441719614733163691521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145229666803774260953675008381749813278216096313197317441719614733163691521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (674689982341330853950485984784981055613877861578075251789415841281 : Int) * 145229666803774260953675008381749813278216096313197317441719614733163691521 = (674689982341330853950485984784981055613877861578075251789415841281 : Int) * 145229666803774260953675008381749813278216096313197317441719614733163691521 := rfl
  have hBridge19 : (q11EdgeS002G024082F03LogP2 * (q11EdgeS002G024082F03LogY ^ 2)) = q11EdgeS002G024082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F03LogY ^ 2) 2 q11EdgeS002G024082F03LogP2 q11EdgeS002G024082F03LogP3 q11EdgeS002G024082F03LogP2_exact hBridge19
theorem q11EdgeS002G024082F03LogP4_exact : (q11EdgeS002G024082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G024082F03LogP4 := by
  have hBridge1 : q11EdgeS002G024082F03LogP4 = N3.frac (5917510208937567930195056305131482566480825080723588838496878134953659644374732541962241) (763379432365355401866110935117168121929998412468586663371223143333060000005506429913153686843074561) := rfl
  have hBridge2 : q11EdgeS002G024082F03LogP3 = N3.frac (674689982341330853950485984784981055613877861578075251789415841281) (145229666803774260953675008381749813278216096313197317441719614733163691521) := rfl
  have hBridge3 : q11EdgeS002G024082F03LogY = N3.frac (93652069119) (2292675324671) := rfl
  have hInt4 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93652069119 : Int) * (93652069119 : Int) * (5256360144355275261258241 : Int) = (8770710050269953436161 : Int) * 2292675324671 * 2292675324671 := rfl
  have hBridge8 : (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) = N3.frac (8770710050269953436161) (5256360144355275261258241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F03LogY ^ 2) = (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) := pow_two q11EdgeS002G024082F03LogY
  have hBridge10 : (q11EdgeS002G024082F03LogY ^ 2) = N3.frac (8770710050269953436161) (5256360144355275261258241) := hBridge9.trans hBridge8
  have hInt11 : (145229666803774260953675008381749813278216096313197317441719614733163691521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (763379432365355401866110935117168121929998412468586663371223143333060000005506429913153686843074561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (674689982341330853950485984784981055613877861578075251789415841281 : Int) * (8770710050269953436161 : Int) * (763379432365355401866110935117168121929998412468586663371223143333060000005506429913153686843074561 : Int) = (5917510208937567930195056305131482566480825080723588838496878134953659644374732541962241 : Int) * 145229666803774260953675008381749813278216096313197317441719614733163691521 * 5256360144355275261258241 := rfl
  have hBridge15 : (q11EdgeS002G024082F03LogP3 * (q11EdgeS002G024082F03LogY ^ 2)) = N3.frac (5917510208937567930195056305131482566480825080723588838496878134953659644374732541962241) (763379432365355401866110935117168121929998412468586663371223143333060000005506429913153686843074561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (763379432365355401866110935117168121929998412468586663371223143333060000005506429913153686843074561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (763379432365355401866110935117168121929998412468586663371223143333060000005506429913153686843074561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5917510208937567930195056305131482566480825080723588838496878134953659644374732541962241 : Int) * 763379432365355401866110935117168121929998412468586663371223143333060000005506429913153686843074561 = (5917510208937567930195056305131482566480825080723588838496878134953659644374732541962241 : Int) * 763379432365355401866110935117168121929998412468586663371223143333060000005506429913153686843074561 := rfl
  have hBridge19 : (q11EdgeS002G024082F03LogP3 * (q11EdgeS002G024082F03LogY ^ 2)) = q11EdgeS002G024082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F03LogY ^ 2) 3 q11EdgeS002G024082F03LogP3 q11EdgeS002G024082F03LogP4 q11EdgeS002G024082F03LogP3_exact hBridge19
theorem q11EdgeS002G024082F03LogP5_exact : (q11EdgeS002G024082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G024082F03LogP5 := by
  have hBridge1 : q11EdgeS002G024082F03LogP5 = N3.frac (51900766262103779082339972311611072753778277883516207749732118963063298057998902173351310183250103079465996801) (4012597223305807608036898099381656680122188337378304212049129508310926632262125115919319466654590174254185085945777838707201) := rfl
  have hBridge2 : q11EdgeS002G024082F03LogP4 = N3.frac (5917510208937567930195056305131482566480825080723588838496878134953659644374732541962241) (763379432365355401866110935117168121929998412468586663371223143333060000005506429913153686843074561) := rfl
  have hBridge3 : q11EdgeS002G024082F03LogY = N3.frac (93652069119) (2292675324671) := rfl
  have hInt4 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93652069119 : Int) * (93652069119 : Int) * (5256360144355275261258241 : Int) = (8770710050269953436161 : Int) * 2292675324671 * 2292675324671 := rfl
  have hBridge8 : (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) = N3.frac (8770710050269953436161) (5256360144355275261258241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F03LogY ^ 2) = (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) := pow_two q11EdgeS002G024082F03LogY
  have hBridge10 : (q11EdgeS002G024082F03LogY ^ 2) = N3.frac (8770710050269953436161) (5256360144355275261258241) := hBridge9.trans hBridge8
  have hInt11 : (763379432365355401866110935117168121929998412468586663371223143333060000005506429913153686843074561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4012597223305807608036898099381656680122188337378304212049129508310926632262125115919319466654590174254185085945777838707201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5917510208937567930195056305131482566480825080723588838496878134953659644374732541962241 : Int) * (8770710050269953436161 : Int) * (4012597223305807608036898099381656680122188337378304212049129508310926632262125115919319466654590174254185085945777838707201 : Int) = (51900766262103779082339972311611072753778277883516207749732118963063298057998902173351310183250103079465996801 : Int) * 763379432365355401866110935117168121929998412468586663371223143333060000005506429913153686843074561 * 5256360144355275261258241 := rfl
  have hBridge15 : (q11EdgeS002G024082F03LogP4 * (q11EdgeS002G024082F03LogY ^ 2)) = N3.frac (51900766262103779082339972311611072753778277883516207749732118963063298057998902173351310183250103079465996801) (4012597223305807608036898099381656680122188337378304212049129508310926632262125115919319466654590174254185085945777838707201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4012597223305807608036898099381656680122188337378304212049129508310926632262125115919319466654590174254185085945777838707201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4012597223305807608036898099381656680122188337378304212049129508310926632262125115919319466654590174254185085945777838707201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51900766262103779082339972311611072753778277883516207749732118963063298057998902173351310183250103079465996801 : Int) * 4012597223305807608036898099381656680122188337378304212049129508310926632262125115919319466654590174254185085945777838707201 = (51900766262103779082339972311611072753778277883516207749732118963063298057998902173351310183250103079465996801 : Int) * 4012597223305807608036898099381656680122188337378304212049129508310926632262125115919319466654590174254185085945777838707201 := rfl
  have hBridge19 : (q11EdgeS002G024082F03LogP4 * (q11EdgeS002G024082F03LogY ^ 2)) = q11EdgeS002G024082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F03LogY ^ 2) 4 q11EdgeS002G024082F03LogP4 q11EdgeS002G024082F03LogP5 q11EdgeS002G024082F03LogP4_exact hBridge19
theorem q11EdgeS002G024082F03LogP6_exact : (q11EdgeS002G024082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G024082F03LogP6 := by
  have hBridge1 : q11EdgeS002G024082F03LogP6 = N3.frac (455206572271745339532302787790230278370765324632346143458639691380110970104783019730081300318160897811588082688957843527388983720961) (21091656119935291561451188451283900950480906444382166086707036040485935998442524401844190289541419737121924710359140284400260486471384352700047293441) := rfl
  have hBridge2 : q11EdgeS002G024082F03LogP5 = N3.frac (51900766262103779082339972311611072753778277883516207749732118963063298057998902173351310183250103079465996801) (4012597223305807608036898099381656680122188337378304212049129508310926632262125115919319466654590174254185085945777838707201) := rfl
  have hBridge3 : q11EdgeS002G024082F03LogY = N3.frac (93652069119) (2292675324671) := rfl
  have hInt4 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93652069119 : Int) * (93652069119 : Int) * (5256360144355275261258241 : Int) = (8770710050269953436161 : Int) * 2292675324671 * 2292675324671 := rfl
  have hBridge8 : (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) = N3.frac (8770710050269953436161) (5256360144355275261258241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F03LogY ^ 2) = (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) := pow_two q11EdgeS002G024082F03LogY
  have hBridge10 : (q11EdgeS002G024082F03LogY ^ 2) = N3.frac (8770710050269953436161) (5256360144355275261258241) := hBridge9.trans hBridge8
  have hInt11 : (4012597223305807608036898099381656680122188337378304212049129508310926632262125115919319466654590174254185085945777838707201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21091656119935291561451188451283900950480906444382166086707036040485935998442524401844190289541419737121924710359140284400260486471384352700047293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51900766262103779082339972311611072753778277883516207749732118963063298057998902173351310183250103079465996801 : Int) * (8770710050269953436161 : Int) * (21091656119935291561451188451283900950480906444382166086707036040485935998442524401844190289541419737121924710359140284400260486471384352700047293441 : Int) = (455206572271745339532302787790230278370765324632346143458639691380110970104783019730081300318160897811588082688957843527388983720961 : Int) * 4012597223305807608036898099381656680122188337378304212049129508310926632262125115919319466654590174254185085945777838707201 * 5256360144355275261258241 := rfl
  have hBridge15 : (q11EdgeS002G024082F03LogP5 * (q11EdgeS002G024082F03LogY ^ 2)) = N3.frac (455206572271745339532302787790230278370765324632346143458639691380110970104783019730081300318160897811588082688957843527388983720961) (21091656119935291561451188451283900950480906444382166086707036040485935998442524401844190289541419737121924710359140284400260486471384352700047293441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21091656119935291561451188451283900950480906444382166086707036040485935998442524401844190289541419737121924710359140284400260486471384352700047293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21091656119935291561451188451283900950480906444382166086707036040485935998442524401844190289541419737121924710359140284400260486471384352700047293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (455206572271745339532302787790230278370765324632346143458639691380110970104783019730081300318160897811588082688957843527388983720961 : Int) * 21091656119935291561451188451283900950480906444382166086707036040485935998442524401844190289541419737121924710359140284400260486471384352700047293441 = (455206572271745339532302787790230278370765324632346143458639691380110970104783019730081300318160897811588082688957843527388983720961 : Int) * 21091656119935291561451188451283900950480906444382166086707036040485935998442524401844190289541419737121924710359140284400260486471384352700047293441 := rfl
  have hBridge19 : (q11EdgeS002G024082F03LogP5 * (q11EdgeS002G024082F03LogY ^ 2)) = q11EdgeS002G024082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F03LogY ^ 2) 5 q11EdgeS002G024082F03LogP5 q11EdgeS002G024082F03LogP6 q11EdgeS002G024082F03LogP5_exact hBridge19
def q11EdgeS002G024082F03LogPositive : QI := ⟨((487561683649 : Rat) / 137438953472), ((1950246734597 : Rat) / 549755813888)⟩
theorem q11EdgeS002G024082F03LogPositive_exact : logPos q11EdgeS002G024082F03LogArgument q11EdgeS002G024082F03LogK = q11EdgeS002G024082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G024082F03LogArgument q11EdgeS002G024082F03LogK q11EdgeS002G024082F03LogDown q11EdgeS002G024082F03LogUp q11EdgeS002G024082F03LogY q11EdgeS002G024082F03LogH0 q11EdgeS002G024082F03LogP6 q11EdgeS002G024082F03LogPositive
    q11EdgeS002G024082F03LogDown_exact q11EdgeS002G024082F03LogUp_exact q11EdgeS002G024082F03LogY_exact q11EdgeS002G024082F03LogH0_exact q11EdgeS002G024082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F03LogDown = N3.frac (1193163696895) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G024082F03LogUp = N3.frac (4660795691) (4294967296) := rfl
  have hBridge6 : q11EdgeS002G024082F03LogY = N3.frac (93652069119) (2292675324671) := rfl
  have hBridge7 : q11EdgeS002G024082F03LogH0 = N3.frac (220815718945849594089280837790327885361124017340870447616381962904328057249074101119284436988395473835678546557000372658647956) (220692847281819418442029395465991117406720358555806731662702122957100964774416881375562570666002459583980179727017781128896055) := rfl
  have hBridge8 : q11EdgeS002G024082F03LogP6 = N3.frac (455206572271745339532302787790230278370765324632346143458639691380110970104783019730081300318160897811588082688957843527388983720961) (21091656119935291561451188451283900950480906444382166086707036040485935998442524401844190289541419737121924710359140284400260486471384352700047293441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1193163696895 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1193163696894 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G024082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2292675324671 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2292675324670 rfl
  have hInt15 : (0 : Int) * 2292675324671 ≤ (93652069119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93652069119 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G024082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (220692847281819418442029395465991117406720358555806731662702122957100964774416881375562570666002459583980179727017781128896055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (505977045294412755012172149242117040439254677609239731187112965411832417019113557782421209786952569728386314146069423500281779796936072905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93652069119 : Int) * (220815718945849594089280837790327885361124017340870447616381962904328057249074101119284436988395473835678546557000372658647956 : Int) * (505977045294412755012172149242117040439254677609239731187112965411832417019113557782421209786952569728386314146069423500281779796936072905 : Int) = (20679848973278384003827422877742014349513094747538153743793872386621025201741276716776021356658213116565723290421658373536456168400070764 : Int) * 2292675324671 * 220692847281819418442029395465991117406720358555806731662702122957100964774416881375562570666002459583980179727017781128896055 := rfl
  have hBridge21 : (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogH0) = N3.frac (20679848973278384003827422877742014349513094747538153743793872386621025201741276716776021356658213116565723290421658373536456168400070764) (505977045294412755012172149242117040439254677609239731187112965411832417019113557782421209786952569728386314146069423500281779796936072905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (505977045294412755012172149242117040439254677609239731187112965411832417019113557782421209786952569728386314146069423500281779796936072905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (505977045294412755012172149242117040439254677609239731187112965411832417019113557782421209786952569728386314146069423500281779796936072905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (20679848973278384003827422877742014349513094747538153743793872386621025201741276716776021356658213116565723290421658373536456168400070764 : Int) * (505977045294412755012172149242117040439254677609239731187112965411832417019113557782421209786952569728386314146069423500281779796936072905 : Int) = (41359697946556768007654845755484028699026189495076307487587744773242050403482553433552042713316426233131446580843316747072912336800141528 : Int) * 1 * 505977045294412755012172149242117040439254677609239731187112965411832417019113557782421209786952569728386314146069423500281779796936072905 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogH0)) = N3.frac (41359697946556768007654845755484028699026189495076307487587744773242050403482553433552042713316426233131446580843316747072912336800141528) (505977045294412755012172149242117040439254677609239731187112965411832417019113557782421209786952569728386314146069423500281779796936072905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21091656119935291561451188451283900950480906444382166086707036040485935998442524401844190289541419737121924710359140284400260486471384352700047293441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48356319542621728696161150030466123278439217675960258836843299391381191615838541183330969043229479991508296206435059588549802487337753523977410103966899483782911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93652069119 : Int) * (455206572271745339532302787790230278370765324632346143458639691380110970104783019730081300318160897811588082688957843527388983720961 : Int) * (48356319542621728696161150030466123278439217675960258836843299391381191615838541183330969043229479991508296206435059588549802487337753523977410103966899483782911 : Int) = (42631037369816563388645343815367035302905524891396954290321614094846981074143282036259114660885801092813942959142967340104219873034605381103359 : Int) * 2292675324671 * 21091656119935291561451188451283900950480906444382166086707036040485935998442524401844190289541419737121924710359140284400260486471384352700047293441 := rfl
  have hBridge31 : (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogP6) = N3.frac (42631037369816563388645343815367035302905524891396954290321614094846981074143282036259114660885801092813942959142967340104219873034605381103359) (48356319542621728696161150030466123278439217675960258836843299391381191615838541183330969043229479991508296206435059588549802487337753523977410103966899483782911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2292675324671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (93652069119 : Int) * (93652069119 : Int) * (5256360144355275261258241 : Int) = (8770710050269953436161 : Int) * 2292675324671 * 2292675324671 := rfl
  have hBridge36 : (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) = N3.frac (8770710050269953436161) (5256360144355275261258241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G024082F03LogY ^ 2) = (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogY) := pow_two q11EdgeS002G024082F03LogY
  have hBridge38 : (q11EdgeS002G024082F03LogY ^ 2) = N3.frac (8770710050269953436161) (5256360144355275261258241) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5256360144355275261258241 - (8770710050269953436161 : Int) * 1) * (5256360144355275261258241 : Int) = (5247589434305005307822080 : Int) * 1 * 5256360144355275261258241 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G024082F03LogY ^ 2)) = N3.frac (5247589434305005307822080) (5256360144355275261258241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48356319542621728696161150030466123278439217675960258836843299391381191615838541183330969043229479991508296206435059588549802487337753523977410103966899483782911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5256360144355275261258241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48275632670687735943411527070451612399222395831916157428185253634106652960029095204661962915597676178945126786349490586792402403206065677351167561476892975431680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5247589434305005307822080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (42631037369816563388645343815367035302905524891396954290321614094846981074143282036259114660885801092813942959142967340104219873034605381103359 : Int) * 5256360144355275261258241 * (48275632670687735943411527070451612399222395831916157428185253634106652960029095204661962915597676178945126786349490586792402403206065677351167561476892975431680 : Int) = (42631037369816563388645343815367035302905524891396954290321614094846981074143282036259114660885801092813942959142967340104219873034605381103359 : Int) * 48356319542621728696161150030466123278439217675960258836843299391381191615838541183330969043229479991508296206435059588549802487337753523977410103966899483782911 * (5247589434305005307822080 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogP6) / ((1 : Rat) - (q11EdgeS002G024082F03LogY ^ 2))) = N3.frac (42631037369816563388645343815367035302905524891396954290321614094846981074143282036259114660885801092813942959142967340104219873034605381103359) (48275632670687735943411527070451612399222395831916157428185253634106652960029095204661962915597676178945126786349490586792402403206065677351167561476892975431680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48275632670687735943411527070451612399222395831916157428185253634106652960029095204661962915597676178945126786349490586792402403206065677351167561476892975431680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24137816335343867971705763535225806199611197915958078714092626817053326480014547602330981457798838089472563393174745293396201201603032838675583780738446487715840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (42631037369816563388645343815367035302905524891396954290321614094846981074143282036259114660885801092813942959142967340104219873034605381103359 : Int) * (24137816335343867971705763535225806199611197915958078714092626817053326480014547602330981457798838089472563393174745293396201201603032838675583780738446487715840 : Int) = (42631037369816563388645343815367035302905524891396954290321614094846981074143282036259114660885801092813942959142967340104219873034605381103359 : Int) * 1 * 48275632670687735943411527070451612399222395831916157428185253634106652960029095204661962915597676178945126786349490586792402403206065677351167561476892975431680 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogP6) / ((1 : Rat) - (q11EdgeS002G024082F03LogY ^ 2)))) = N3.frac (42631037369816563388645343815367035302905524891396954290321614094846981074143282036259114660885801092813942959142967340104219873034605381103359) (24137816335343867971705763535225806199611197915958078714092626817053326480014547602330981457798838089472563393174745293396201201603032838675583780738446487715840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G024082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G024082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G024082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G024082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((4660795691 : Int) * 1099511627776 - (1193163696895 : Int) * 4294967296) * (1099511627776 : Int) = (1 : Int) * 4294967296 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G024082F03LogUp - q11EdgeS002G024082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1193163696895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1193163696895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1193163696895 : Int) = (1 : Int) * 1099511627776 * (1193163696895 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G024082F03LogUp - q11EdgeS002G024082F03LogDown) / q11EdgeS002G024082F03LogDown) = N3.frac (1) (1193163696895) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (505977045294412755012172149242117040439254677609239731187112965411832417019113557782421209786952569728386314146069423500281779796936072905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24137816335343867971705763535225806199611197915958078714092626817053326480014547602330981457798838089472563393174745293396201201603032838675583780738446487715840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (53103195937756509537752679777496773639144635415107773171003778997517318256032004725128159207157443796839639464984439645471642643526672245086284317624582272974848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((41359697946556768007654845755484028699026189495076307487587744773242050403482553433552042713316426233131446580843316747072912336800141528 : Int) * 24137816335343867971705763535225806199611197915958078714092626817053326480014547602330981457798838089472563393174745293396201201603032838675583780738446487715840 - (42631037369816563388645343815367035302905524891396954290321614094846981074143282036259114660885801092813942959142967340104219873034605381103359 : Int) * 505977045294412755012172149242117040439254677609239731187112965411832417019113557782421209786952569728386314146069423500281779796936072905) * (53103195937756509537752679777496773639144635415107773171003778997517318256032004725128159207157443796839639464984439645471642643526672245086284317624582272974848 : Int) = (4340774279007954303847249722651273924583934541977638934337483431601583346596588079197813943011886556520500799169459473507965108979863069013534869128423150439375 : Int) * 505977045294412755012172149242117040439254677609239731187112965411832417019113557782421209786952569728386314146069423500281779796936072905 * 24137816335343867971705763535225806199611197915958078714092626817053326480014547602330981457798838089472563393174745293396201201603032838675583780738446487715840 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogP6) / ((1 : Rat) - (q11EdgeS002G024082F03LogY ^ 2))))) = N3.frac (4340774279007954303847249722651273924583934541977638934337483431601583346596588079197813943011886556520500799169459473507965108979863069013534869128423150439375) (53103195937756509537752679777496773639144635415107773171003778997517318256032004725128159207157443796839639464984439645471642643526672245086284317624582272974848) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G024082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (53103195937756509537752679777496773639144635415107773171003778997517318256032004725128159207157443796839639464984439645471642643526672245086284317624582272974848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5064315408492709115767734506368329395212615529547478978252771281959277940371704552185836716380829219516719767092174496218837990143458580502155715715845324800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4340774279007954303847249722651273924583934541977638934337483431601583346596588079197813943011886556520500799169459473507965108979863069013534869128423150439375 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 53103195937756509537752679777496773639144635415107773171003778997517318256032004725128159207157443796839639464984439645471642643526672245086284317624582272974848) * (5064315408492709115767734506368329395212615529547478978252771281959277940371704552185836716380829219516719767092174496218837990143458580502155715715845324800000000000000000000 : Int) = (17965548228635719515754923665842059523019589513585883205965329242912404586263437522172319981623310297643376081018793194671582357644181946848548950020109968840366615970093927583 : Int) * 53103195937756509537752679777496773639144635415107773171003778997517318256032004725128159207157443796839639464984439645471642643526672245086284317624582272974848 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogP6) / ((1 : Rat) - (q11EdgeS002G024082F03LogY ^ 2))))) + ((q11EdgeS002G024082F03LogK : Rat) * L2.lo)) = N3.frac (17965548228635719515754923665842059523019589513585883205965329242912404586263437522172319981623310297643376081018793194671582357644181946848548950020109968840366615970093927583) (5064315408492709115767734506368329395212615529547478978252771281959277940371704552185836716380829219516719767092174496218837990143458580502155715715845324800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (505977045294412755012172149242117040439254677609239731187112965411832417019113557782421209786952569728386314146069423500281779796936072905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24137816335343867971705763535225806199611197915958078714092626817053326480014547602330981457798838089472563393174745293396201201603032838675583780738446487715840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (265515979688782547688763398887483868195723177075538865855018894987586591280160023625640796035787218984198197324922198227358213217633361225431421588122911364874240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((41359697946556768007654845755484028699026189495076307487587744773242050403482553433552042713316426233131446580843316747072912336800141528 : Int) * 24137816335343867971705763535225806199611197915958078714092626817053326480014547602330981457798838089472563393174745293396201201603032838675583780738446487715840 + (42631037369816563388645343815367035302905524891396954290321614094846981074143282036259114660885801092813942959142967340104219873034605381103359 : Int) * 505977045294412755012172149242117040439254677609239731187112965411832417019113557782421209786952569728386314146069423500281779796936072905) * (265515979688782547688763398887483868195723177075538865855018894987586591280160023625640796035787218984198197324922198227358213217633361225431421588122911364874240 : Int) = (21703871395039772457119070749220764173117236647962971335608964768740911120058450482622653346211637580303026535334921409446570646044596827360511552403434136470773 : Int) * 505977045294412755012172149242117040439254677609239731187112965411832417019113557782421209786952569728386314146069423500281779796936072905 * 24137816335343867971705763535225806199611197915958078714092626817053326480014547602330981457798838089472563393174745293396201201603032838675583780738446487715840 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogP6) / ((1 : Rat) - (q11EdgeS002G024082F03LogY ^ 2))))) = N3.frac (21703871395039772457119070749220764173117236647962971335608964768740911120058450482622653346211637580303026535334921409446570646044596827360511552403434136470773) (265515979688782547688763398887483868195723177075538865855018894987586591280160023625640796035787218984198197324922198227358213217633361225431421588122911364874240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (265515979688782547688763398887483868195723177075538865855018894987586591280160023625640796035787218984198197324922198227358213217633361225431421588122911364874240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1193163696895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (53103195937756509537752679777496773639144635415107773171003778997517318256032004725128159207157443796839639464984439645471642643526672245086284317624582272974848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((21703871395039772457119070749220764173117236647962971335608964768740911120058450482622653346211637580303026535334921409446570646044596827360511552403434136470773 : Int) * 1193163696895 + (1 : Int) * 265515979688782547688763398887483868195723177075538865855018894987586591280160023625640796035787218984198197324922198227358213217633361225431421588122911364874240) * (53103195937756509537752679777496773639144635415107773171003778997517318256032004725128159207157443796839639464984439645471642643526672245086284317624582272974848 : Int) = (4340774279052460702998930201797868842823985930542168069411901535899810643966406756288339468732082762237510859235669416166154584190127103656038596261261992014897 : Int) * 265515979688782547688763398887483868195723177075538865855018894987586591280160023625640796035787218984198197324922198227358213217633361225431421588122911364874240 * 1193163696895 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogP6) / ((1 : Rat) - (q11EdgeS002G024082F03LogY ^ 2))))) + ((q11EdgeS002G024082F03LogUp - q11EdgeS002G024082F03LogDown) / q11EdgeS002G024082F03LogDown)) = N3.frac (4340774279052460702998930201797868842823985930542168069411901535899810643966406756288339468732082762237510859235669416166154584190127103656038596261261992014897) (53103195937756509537752679777496773639144635415107773171003778997517318256032004725128159207157443796839639464984439645471642643526672245086284317624582272974848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G024082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (53103195937756509537752679777496773639144635415107773171003778997517318256032004725128159207157443796839639464984439645471642643526672245086284317624582272974848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5064315408492709115767734506368329395212615529547478978252771281959277940371704552185836716380829219516719767092174496218837990143458580502155715715845324800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4340774279052460702998930201797868842823985930542168069411901535899810643966406756288339468732082762237510859235669416166154584190127103656038596261261992014897 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 53103195937756509537752679777496773639144635415107773171003778997517318256032004725128159207157443796839639464984439645471642643526672245086284317624582272974848) * (5064315408492709115767734506368329395212615529547478978252771281959277940371704552185836716380829219516719767092174496218837990143458580502155715715845324800000000000000000000 : Int) = (17965548228639963976758913501470128205301924297850639695077243046144003074424985905129598435164146272273984721317827042637050542357086517701769121028265047995425803056973935457 : Int) * 53103195937756509537752679777496773639144635415107773171003778997517318256032004725128159207157443796839639464984439645471642643526672245086284317624582272974848 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogP6) / ((1 : Rat) - (q11EdgeS002G024082F03LogY ^ 2))))) + ((q11EdgeS002G024082F03LogUp - q11EdgeS002G024082F03LogDown) / q11EdgeS002G024082F03LogDown)) + ((q11EdgeS002G024082F03LogK : Rat) * L2.hi)) = N3.frac (17965548228639963976758913501470128205301924297850639695077243046144003074424985905129598435164146272273984721317827042637050542357086517701769121028265047995425803056973935457) (5064315408492709115767734506368329395212615529547478978252771281959277940371704552185836716380829219516719767092174496218837990143458580502155715715845324800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5064315408492709115767734506368329395212615529547478978252771281959277940371704552185836716380829219516719767092174496218837990143458580502155715715845324800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3900493469192 : Int) * 5064315408492709115767734506368329395212615529547478978252771281959277940371704552185836716380829219516719767092174496218837990143458580502155715715845324800000000000000000000 ≤ (17965548228635719515754923665842059523019589513585883205965329242912404586263437522172319981623310297643376081018793194671582357644181946848548950020109968840366615970093927583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1265781905253084073615216189305025529414048802717249036938461113013596807170574001465975152959493591679023128822489185334828567147612353137533160170103460286651652397395345408 rfl
  have hInt114 : (17965548228635719515754923665842059523019589513585883205965329242912404586263437522172319981623310297643376081018793194671582357644181946848548950020109968840366615970093927583 : Int) * 1099511627776 < ((3900493469192 : Int)+1) * 5064315408492709115767734506368329395212615529547478978252771281959277940371704552185836716380829219516719767092174496218837990143458580502155715715845324800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3798533503239625042152518317063303865798566726830229941314310168945681133201130550719861563421335627837696638269685310884009422995846227364622555545741864513348347602604654591 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogP6) / ((1 : Rat) - (q11EdgeS002G024082F03LogY ^ 2))))) + ((q11EdgeS002G024082F03LogK : Rat) * L2.lo))) = N3.frac (3900493469192) 1099511627776 := root129_rdn_cert (3900493469192 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5064315408492709115767734506368329395212615529547478978252771281959277940371704552185836716380829219516719767092174496218837990143458580502155715715845324800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3900493469194 : Int)-1) * 5064315408492709115767734506368329395212615529547478978252771281959277940371704552185836716380829219516719767092174496218837990143458580502155715715845324800000000000000000000 < (17965548228639963976758913501470128205301924297850639695077243046144003074424985905129598435164146272273984721317827042637050542357086517701769121028265047995425803056973935457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 868300724288994359823957854313985590929631964868936484463512668019047064736718568856691790498610780963080938363144300741534508778989169129051496875511635005408643130832453631 rfl
  have hInt118 : (17965548228639963976758913501470128205301924297850639695077243046144003074424985905129598435164146272273984721317827042637050542357086517701769121028265047995425803056973935457 : Int) * 1099511627776 ≤ (3900493469194 : Int) * 5064315408492709115767734506368329395212615529547478978252771281959277940371704552185836716380829219516719767092174496218837990143458580502155715715845324800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4196014684203714755943776652054343804282983564678542493789258613940230875634985983329144925882218438553638828729030195477303481364469411373104218840333689794591356869167546368 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogP6) / ((1 : Rat) - (q11EdgeS002G024082F03LogY ^ 2))))) + ((q11EdgeS002G024082F03LogUp - q11EdgeS002G024082F03LogDown) / q11EdgeS002G024082F03LogDown)) + ((q11EdgeS002G024082F03LogK : Rat) * L2.hi))) = N3.frac (3900493469194) 1099511627776 := root129_rup_cert (3900493469194 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G024082F03LogPositive.lo = N3.frac (487561683649) (137438953472) := rfl
  have hBridge121 : q11EdgeS002G024082F03LogPositive.hi = N3.frac (1950246734597) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3900493469192 : Int) * 137438953472 = (487561683649 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogP6) / ((1 : Rat) - (q11EdgeS002G024082F03LogY ^ 2))))) + ((q11EdgeS002G024082F03LogK : Rat) * L2.lo))) = q11EdgeS002G024082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3900493469194 : Int) * 549755813888 = (1950246734597 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082F03LogY * q11EdgeS002G024082F03LogP6) / ((1 : Rat) - (q11EdgeS002G024082F03LogY ^ 2))))) + ((q11EdgeS002G024082F03LogUp - q11EdgeS002G024082F03LogDown) / q11EdgeS002G024082F03LogDown)) + ((q11EdgeS002G024082F03LogK : Rat) * L2.hi))) = q11EdgeS002G024082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G024082F03LogValue : QI := ⟨((487561683649 : Rat) / 137438953472), ((1950246734597 : Rat) / 549755813888)⟩
theorem q11EdgeS002G024082F03LogValue_exact : logI q11EdgeS002G024082F03LogArgument = q11EdgeS002G024082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G024082F03LogArgument q11EdgeS002G024082F03LogK q11EdgeS002G024082F03LogPositive q11EdgeS002G024082F03LogValue q11EdgeS002G024082F03LogK_exact q11EdgeS002G024082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F03LogArgument = N3.frac (87937897968637068747288798328349480503401) (2532362637831237526480028559360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2532362637831237526480028559360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2532362637831237526480028559360024999999 rfl
  have hInt7 : (0 : Int) * 2532362637831237526480028559360025000000 < (87937897968637068747288798328349480503401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87937897968637068747288798328349480503400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G024082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082F03LogPositive.lo = N3.frac (487561683649) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G024082F03LogPositive.hi = N3.frac (1950246734597) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G024082F03LogValue.lo = N3.frac (487561683649) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G024082F03LogValue.hi = N3.frac (1950246734597) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (487561683649 : Int) * 137438953472 = (487561683649 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G024082F03LogPositive.lo = q11EdgeS002G024082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1950246734597 : Int) * 549755813888 = (1950246734597 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G024082F03LogPositive.hi = q11EdgeS002G024082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G024082F03AtanMagnitude : Rat := ((98800199262485935567 : Rat) / 3065644755000000000)
def q11EdgeS002G024082F03AtanReduced : Rat := ((3065644755000000000 : Rat) / 98800199262485935567)
def q11EdgeS002G024082F03AtanRatio : Rat := ((3065644755000000000 : Rat) / 98800199262485935567)
def q11EdgeS002G024082F03AtanDown : Rat := ((34116449965 : Rat) / 1099511627776)
def q11EdgeS002G024082F03AtanUp : Rat := ((17058224983 : Rat) / 549755813888)
def q11EdgeS002G024082F03AtanIndex : Nat := 0
theorem q11EdgeS002G024082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G024082F03AtanArgument = q11EdgeS002G024082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G024082F03AtanArgument = N3.frac (98800199262485935567) (3065644755000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3065644755000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3065644754999999999 rfl
  have hInt5 : (0 : Int) * 3065644755000000000 ≤ (98800199262485935567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98800199262485935567 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G024082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G024082F03AtanMagnitude = N3.frac (98800199262485935567) (3065644755000000000) := rfl
  have hInt8 : (3065644755000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3065644755000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (98800199262485935567 : Int) * 3065644755000000000 = (98800199262485935567 : Int) * 3065644755000000000 := rfl
  have hBridge11 : q11EdgeS002G024082F03AtanArgument = q11EdgeS002G024082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G024082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G024082F03AtanMagnitude = q11EdgeS002G024082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G024082F03AtanMagnitude = N3.frac (98800199262485935567) (3065644755000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3065644755000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3065644754999999999 rfl
  have hInt5 : (1 : Int) * 3065644755000000000 < (98800199262485935567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95734554507485935566 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G024082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3065644755000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98800199262485935567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (98800199262485935567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3065644755000000000 * (98800199262485935567 : Int) = (3065644755000000000 : Int) * 1 * (98800199262485935567 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G024082F03AtanMagnitude) = N3.frac (3065644755000000000) (98800199262485935567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G024082F03AtanReduced = N3.frac (3065644755000000000) (98800199262485935567) := rfl
  have hInt14 : (98800199262485935567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (98800199262485935567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3065644755000000000 : Int) * 98800199262485935567 = (3065644755000000000 : Int) * 98800199262485935567 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G024082F03AtanMagnitude) = q11EdgeS002G024082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G024082F03AtanIndex_exact : atIdx q11EdgeS002G024082F03AtanReduced = q11EdgeS002G024082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G024082F03AtanReduced = N3.frac (3065644755000000000) (98800199262485935567) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (98800199262485935567 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98800199262485935566 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3065644755000000000 : Int) * 8 < (1 : Int) * 98800199262485935567 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74275041222485935566 rfl
  have hBridge13 : q11EdgeS002G024082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G024082F03AtanIndex]
theorem q11EdgeS002G024082F03AtanRatio_exact : (q11EdgeS002G024082F03AtanReduced - (q11EdgeS002G024082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G024082F03AtanReduced * ((q11EdgeS002G024082F03AtanIndex : Rat) / 4)) = q11EdgeS002G024082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G024082F03AtanReduced = N3.frac (3065644755000000000) (98800199262485935567) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G024082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G024082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G024082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G024082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (98800199262485935567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98800199262485935567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3065644755000000000 : Int) * 1 - (0 : Int) * 98800199262485935567) * (98800199262485935567 : Int) = (3065644755000000000 : Int) * 98800199262485935567 * 1 := rfl
  have hBridge16 : (q11EdgeS002G024082F03AtanReduced - ((q11EdgeS002G024082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (3065644755000000000) (98800199262485935567) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (98800199262485935567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3065644755000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 98800199262485935567 * 1 := rfl
  have hBridge22 : (q11EdgeS002G024082F03AtanReduced * ((q11EdgeS002G024082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G024082F03AtanReduced * ((q11EdgeS002G024082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (98800199262485935567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98800199262485935567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3065644755000000000 : Int) * 1 * (98800199262485935567 : Int) = (3065644755000000000 : Int) * 98800199262485935567 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082F03AtanReduced - ((q11EdgeS002G024082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082F03AtanReduced * ((q11EdgeS002G024082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3065644755000000000) (98800199262485935567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G024082F03AtanRatio = N3.frac (3065644755000000000) (98800199262485935567) := rfl
  have hInt35 : (98800199262485935567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (98800199262485935567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3065644755000000000 : Int) * 98800199262485935567 = (3065644755000000000 : Int) * 98800199262485935567 := rfl
  have hBridge38 : ((q11EdgeS002G024082F03AtanReduced - ((q11EdgeS002G024082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082F03AtanReduced * ((q11EdgeS002G024082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G024082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G024082F03AtanDown_exact : rdn q11EdgeS002G024082F03AtanRatio = q11EdgeS002G024082F03AtanDown := by
  have hBridge1 : q11EdgeS002G024082F03AtanRatio = N3.frac (3065644755000000000) (98800199262485935567) := rfl
  have hInt2 : 0 < (98800199262485935567 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34116449965 : Int) * 98800199262485935567 ≤ (3065644755000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82375392592230594845 rfl
  have hInt4 : (3065644755000000000 : Int) * 1099511627776 < ((34116449965 : Int)+1) * 98800199262485935567 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16424806670255340721 rfl
  have hBridge5 : (rdn q11EdgeS002G024082F03AtanRatio) = N3.frac (34116449965) 1099511627776 := root129_rdn_cert (34116449965 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082F03AtanDown = N3.frac (34116449965) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34116449965 : Int) * 1099511627776 = (34116449965 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G024082F03AtanRatio) = q11EdgeS002G024082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G024082F03AtanUp_exact : rup q11EdgeS002G024082F03AtanRatio = q11EdgeS002G024082F03AtanUp := by
  have hBridge1 : q11EdgeS002G024082F03AtanRatio = N3.frac (3065644755000000000) (98800199262485935567) := rfl
  have hInt2 : 0 < (98800199262485935567 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34116449966 : Int)-1) * 98800199262485935567 < (3065644755000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82375392592230594844 rfl
  have hInt4 : (3065644755000000000 : Int) * 1099511627776 ≤ (34116449966 : Int) * 98800199262485935567 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16424806670255340722 rfl
  have hBridge5 : (rup q11EdgeS002G024082F03AtanRatio) = N3.frac (34116449966) 1099511627776 := root129_rup_cert (34116449966 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082F03AtanUp = N3.frac (17058224983) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34116449966 : Int) * 549755813888 = (17058224983 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G024082F03AtanRatio) = q11EdgeS002G024082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G024082F03AtanH0 : Rat := ((1788925197777139022416994078447089928015848951390610658277600551122052804565296950193660967812230567530775202335185264827593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G024082F03AtanH1 : Rat := ((493128171636038713225327258825831334232891295571347062774698452532948135300368122444271866804330271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G024082F03AtanH2 : Rat := ((1223583607005474392373196763501321616159621902523399237648884255538165860893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G024082F03AtanH3 : Rat := ((144580400156105158085776513131622896688466359242799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G024082F03AtanH4 : Rat := ((13287708626336991785256911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G024082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082F03AtanP1 : Rat := ((1163932158214348501225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G024082F03AtanP2 : Rat := ((1354738068925511191235705067077403826500625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G024082F03AtanP3 : Rat := ((1576823204379609056694758955383275125650509645873238905275765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G024082F03AtanP4 : Rat := ((1835315235396023111110646195483038768505170514536065049217513734690688857033125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G024082F03AtanP5 : Rat := ((2136182422938168234315433826275091823366923276079585595017984592122052871924920558862607946407961416015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G024082F03AtanP6 : Rat := ((2486371417869978354233797967994982582167350791435694278822222921230575622851175375422834895089956283331123819899327929931640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G024082F03AtanH6_exact : hsum (-q11EdgeS002G024082F03AtanDown ^ 2) 6 0 = q11EdgeS002G024082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G024082F03AtanDown = N3.frac (34116449965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34116449965 : Int) * (34116449965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1163932158214348501225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F03AtanDown ^ 2) = (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) := pow_two q11EdgeS002G024082F03AtanDown
  have hBridge8 : (q11EdgeS002G024082F03AtanDown ^ 2) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F03AtanDown ^ 2)) = N3.frac (-1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G024082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G024082F03AtanH5_exact : hsum (-q11EdgeS002G024082F03AtanDown ^ 2) 5 1 = q11EdgeS002G024082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G024082F03AtanDown = N3.frac (34116449965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34116449965 : Int) * (34116449965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1163932158214348501225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F03AtanDown ^ 2) = (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) := pow_two q11EdgeS002G024082F03AtanDown
  have hBridge8 : (q11EdgeS002G024082F03AtanDown ^ 2) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F03AtanDown ^ 2)) = N3.frac (-1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1163932158214348501225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F03AtanDown ^ 2)) * q11EdgeS002G024082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082F03AtanDown ^ 2)) * q11EdgeS002G024082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082F03AtanDown ^ 2)) * q11EdgeS002G024082F03AtanH6)) = q11EdgeS002G024082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F03AtanDown ^ 2) 5 0 q11EdgeS002G024082F03AtanH6 q11EdgeS002G024082F03AtanH5 q11EdgeS002G024082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_662198332d35ccfe : q11EdgeS002G024082F03AtanH4 = N3.frac (13287708626336991785256911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G024082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F03AtanH4_exact : hsum (-q11EdgeS002G024082F03AtanDown ^ 2) 4 2 = q11EdgeS002G024082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G024082F03AtanDown = N3.frac (34116449965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34116449965 : Int) * (34116449965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1163932158214348501225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F03AtanDown ^ 2) = (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) := pow_two q11EdgeS002G024082F03AtanDown
  have hBridge8 : (q11EdgeS002G024082F03AtanDown ^ 2) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F03AtanDown ^ 2)) = N3.frac (-1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F03AtanH4 = N3.frac (13287708626336991785256911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_662198332d35ccfe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1163932158214348501225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1163932158214348501225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F03AtanDown ^ 2)) * q11EdgeS002G024082F03AtanH5) = N3.frac (-1163932158214348501225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1163932158214348501225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287708626336991785256911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082F03AtanDown ^ 2)) * q11EdgeS002G024082F03AtanH5)) = N3.frac (13287708626336991785256911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287708626336991785256911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287708626336991785256911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082F03AtanDown ^ 2)) * q11EdgeS002G024082F03AtanH5)) = q11EdgeS002G024082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F03AtanDown ^ 2) 4 1 q11EdgeS002G024082F03AtanH5 q11EdgeS002G024082F03AtanH4 q11EdgeS002G024082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3e6eb5b9f26fde08 : q11EdgeS002G024082F03AtanH3 = N3.frac (144580400156105158085776513131622896688466359242799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G024082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F03AtanH3_exact : hsum (-q11EdgeS002G024082F03AtanDown ^ 2) 3 3 = q11EdgeS002G024082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G024082F03AtanDown = N3.frac (34116449965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34116449965 : Int) * (34116449965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1163932158214348501225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F03AtanDown ^ 2) = (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) := pow_two q11EdgeS002G024082F03AtanDown
  have hBridge8 : (q11EdgeS002G024082F03AtanDown ^ 2) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F03AtanDown ^ 2)) = N3.frac (-1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F03AtanH3 = N3.frac (144580400156105158085776513131622896688466359242799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3e6eb5b9f26fde08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F03AtanH4 = N3.frac (13287708626336991785256911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_662198332d35ccfe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1163932158214348501225 : Int) * (13287708626336991785256911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-15465991379175830912612186755588893924423215975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F03AtanDown ^ 2)) * q11EdgeS002G024082F03AtanH4) = N3.frac (-15465991379175830912612186755588893924423215975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-15465991379175830912612186755588893924423215975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144580400156105158085776513131622896688466359242799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082F03AtanDown ^ 2)) * q11EdgeS002G024082F03AtanH4)) = N3.frac (144580400156105158085776513131622896688466359242799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144580400156105158085776513131622896688466359242799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144580400156105158085776513131622896688466359242799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082F03AtanDown ^ 2)) * q11EdgeS002G024082F03AtanH4)) = q11EdgeS002G024082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F03AtanDown ^ 2) 3 2 q11EdgeS002G024082F03AtanH4 q11EdgeS002G024082F03AtanH3 q11EdgeS002G024082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_03e544ca722eb8c9 : q11EdgeS002G024082F03AtanH2 = N3.frac (1223583607005474392373196763501321616159621902523399237648884255538165860893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G024082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F03AtanH2_exact : hsum (-q11EdgeS002G024082F03AtanDown ^ 2) 2 4 = q11EdgeS002G024082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G024082F03AtanDown = N3.frac (34116449965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34116449965 : Int) * (34116449965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1163932158214348501225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F03AtanDown ^ 2) = (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) := pow_two q11EdgeS002G024082F03AtanDown
  have hBridge8 : (q11EdgeS002G024082F03AtanDown ^ 2) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F03AtanDown ^ 2)) = N3.frac (-1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F03AtanH2 = N3.frac (1223583607005474392373196763501321616159621902523399237648884255538165860893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_03e544ca722eb8c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F03AtanH3 = N3.frac (144580400156105158085776513131622896688466359242799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3e6eb5b9f26fde08
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1163932158214348501225 : Int) * (144580400156105158085776513131622896688466359242799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-168281777189189605605680902704183061764887602280940065877768391523928775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F03AtanDown ^ 2)) * q11EdgeS002G024082F03AtanH3) = N3.frac (-168281777189189605605680902704183061764887602280940065877768391523928775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-168281777189189605605680902704183061764887602280940065877768391523928775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223583607005474392373196763501321616159621902523399237648884255538165860893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082F03AtanDown ^ 2)) * q11EdgeS002G024082F03AtanH3)) = N3.frac (1223583607005474392373196763501321616159621902523399237648884255538165860893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223583607005474392373196763501321616159621902523399237648884255538165860893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223583607005474392373196763501321616159621902523399237648884255538165860893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082F03AtanDown ^ 2)) * q11EdgeS002G024082F03AtanH3)) = q11EdgeS002G024082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F03AtanDown ^ 2) 2 3 q11EdgeS002G024082F03AtanH3 q11EdgeS002G024082F03AtanH2 q11EdgeS002G024082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6d4161c218fc7b88 : q11EdgeS002G024082F03AtanH1 = N3.frac (493128171636038713225327258825831334232891295571347062774698452532948135300368122444271866804330271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G024082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F03AtanH1_exact : hsum (-q11EdgeS002G024082F03AtanDown ^ 2) 1 5 = q11EdgeS002G024082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G024082F03AtanDown = N3.frac (34116449965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34116449965 : Int) * (34116449965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1163932158214348501225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F03AtanDown ^ 2) = (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) := pow_two q11EdgeS002G024082F03AtanDown
  have hBridge8 : (q11EdgeS002G024082F03AtanDown ^ 2) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F03AtanDown ^ 2)) = N3.frac (-1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F03AtanH1 = N3.frac (493128171636038713225327258825831334232891295571347062774698452532948135300368122444271866804330271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d4161c218fc7b88
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F03AtanH2 = N3.frac (1223583607005474392373196763501321616159621902523399237648884255538165860893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_03e544ca722eb8c9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1163932158214348501225 : Int) * (1223583607005474392373196763501321616159621902523399237648884255538165860893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-284833661691515807922755299335204240333449093039727083068158873984621354959844611032375278018785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F03AtanDown ^ 2)) * q11EdgeS002G024082F03AtanH2) = N3.frac (-284833661691515807922755299335204240333449093039727083068158873984621354959844611032375278018785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-284833661691515807922755299335204240333449093039727083068158873984621354959844611032375278018785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493128171636038713225327258825831334232891295571347062774698452532948135300368122444271866804330271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082F03AtanDown ^ 2)) * q11EdgeS002G024082F03AtanH2)) = N3.frac (493128171636038713225327258825831334232891295571347062774698452532948135300368122444271866804330271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493128171636038713225327258825831334232891295571347062774698452532948135300368122444271866804330271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493128171636038713225327258825831334232891295571347062774698452532948135300368122444271866804330271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082F03AtanDown ^ 2)) * q11EdgeS002G024082F03AtanH2)) = q11EdgeS002G024082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F03AtanDown ^ 2) 1 4 q11EdgeS002G024082F03AtanH2 q11EdgeS002G024082F03AtanH1 q11EdgeS002G024082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_087d5a22c2cb3cf5 : q11EdgeS002G024082F03AtanH0 = N3.frac (1788925197777139022416994078447089928015848951390610658277600551122052804565296950193660967812230567530775202335185264827593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G024082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F03AtanH0_exact : hsum (-q11EdgeS002G024082F03AtanDown ^ 2) 0 6 = q11EdgeS002G024082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G024082F03AtanDown = N3.frac (34116449965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34116449965 : Int) * (34116449965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1163932158214348501225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F03AtanDown ^ 2) = (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) := pow_two q11EdgeS002G024082F03AtanDown
  have hBridge8 : (q11EdgeS002G024082F03AtanDown ^ 2) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F03AtanDown ^ 2)) = N3.frac (-1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F03AtanH0 = N3.frac (1788925197777139022416994078447089928015848951390610658277600551122052804565296950193660967812230567530775202335185264827593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_087d5a22c2cb3cf5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F03AtanH1 = N3.frac (493128171636038713225327258825831334232891295571347062774698452532948135300368122444271866804330271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d4161c218fc7b88
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1163932158214348501225 : Int) * (493128171636038713225327258825831334232891295571347062774698452532948135300368122444271866804330271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-573967737088630214557907750997300894637163040041236114046382960615997492373997684683262010904949654305695841928748081975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F03AtanDown ^ 2)) * q11EdgeS002G024082F03AtanH1) = N3.frac (-573967737088630214557907750997300894637163040041236114046382960615997492373997684683262010904949654305695841928748081975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-573967737088630214557907750997300894637163040041236114046382960615997492373997684683262010904949654305695841928748081975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788925197777139022416994078447089928015848951390610658277600551122052804565296950193660967812230567530775202335185264827593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082F03AtanDown ^ 2)) * q11EdgeS002G024082F03AtanH1)) = N3.frac (1788925197777139022416994078447089928015848951390610658277600551122052804565296950193660967812230567530775202335185264827593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788925197777139022416994078447089928015848951390610658277600551122052804565296950193660967812230567530775202335185264827593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788925197777139022416994078447089928015848951390610658277600551122052804565296950193660967812230567530775202335185264827593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082F03AtanDown ^ 2)) * q11EdgeS002G024082F03AtanH1)) = q11EdgeS002G024082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F03AtanDown ^ 2) 0 5 q11EdgeS002G024082F03AtanH1 q11EdgeS002G024082F03AtanH0 q11EdgeS002G024082F03AtanH1_exact hBridge33
theorem q11EdgeS002G024082F03AtanP0_exact : (q11EdgeS002G024082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G024082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G024082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c9392e95c85c7e52 : q11EdgeS002G024082F03AtanP1 = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G024082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F03AtanP1_exact : (q11EdgeS002G024082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G024082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G024082F03AtanP1 = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9392e95c85c7e52
  have hBridge2 : q11EdgeS002G024082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082F03AtanDown = N3.frac (34116449965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34116449965 : Int) * (34116449965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1163932158214348501225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F03AtanDown ^ 2) = (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) := pow_two q11EdgeS002G024082F03AtanDown
  have hBridge10 : (q11EdgeS002G024082F03AtanDown ^ 2) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1163932158214348501225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1163932158214348501225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F03AtanP0 * (q11EdgeS002G024082F03AtanDown ^ 2)) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1163932158214348501225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1163932158214348501225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F03AtanP0 * (q11EdgeS002G024082F03AtanDown ^ 2)) = q11EdgeS002G024082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F03AtanDown ^ 2) 0 q11EdgeS002G024082F03AtanP0 q11EdgeS002G024082F03AtanP1 q11EdgeS002G024082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c4b235eba3e29e9a : q11EdgeS002G024082F03AtanP2 = N3.frac (1354738068925511191235705067077403826500625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G024082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F03AtanP2_exact : (q11EdgeS002G024082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G024082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G024082F03AtanP2 = N3.frac (1354738068925511191235705067077403826500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4b235eba3e29e9a
  have hBridge2 : q11EdgeS002G024082F03AtanP1 = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9392e95c85c7e52
  have hBridge3 : q11EdgeS002G024082F03AtanDown = N3.frac (34116449965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34116449965 : Int) * (34116449965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1163932158214348501225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F03AtanDown ^ 2) = (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) := pow_two q11EdgeS002G024082F03AtanDown
  have hBridge10 : (q11EdgeS002G024082F03AtanDown ^ 2) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1163932158214348501225 : Int) * (1163932158214348501225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1354738068925511191235705067077403826500625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F03AtanP1 * (q11EdgeS002G024082F03AtanDown ^ 2)) = N3.frac (1354738068925511191235705067077403826500625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1354738068925511191235705067077403826500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1354738068925511191235705067077403826500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F03AtanP1 * (q11EdgeS002G024082F03AtanDown ^ 2)) = q11EdgeS002G024082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F03AtanDown ^ 2) 1 q11EdgeS002G024082F03AtanP1 q11EdgeS002G024082F03AtanP2 q11EdgeS002G024082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a5bffbe48176d490 : q11EdgeS002G024082F03AtanP3 = N3.frac (1576823204379609056694758955383275125650509645873238905275765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G024082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F03AtanP3_exact : (q11EdgeS002G024082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G024082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G024082F03AtanP3 = N3.frac (1576823204379609056694758955383275125650509645873238905275765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a5bffbe48176d490
  have hBridge2 : q11EdgeS002G024082F03AtanP2 = N3.frac (1354738068925511191235705067077403826500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4b235eba3e29e9a
  have hBridge3 : q11EdgeS002G024082F03AtanDown = N3.frac (34116449965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34116449965 : Int) * (34116449965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1163932158214348501225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F03AtanDown ^ 2) = (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) := pow_two q11EdgeS002G024082F03AtanDown
  have hBridge10 : (q11EdgeS002G024082F03AtanDown ^ 2) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1354738068925511191235705067077403826500625 : Int) * (1163932158214348501225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1576823204379609056694758955383275125650509645873238905275765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F03AtanP2 * (q11EdgeS002G024082F03AtanDown ^ 2)) = N3.frac (1576823204379609056694758955383275125650509645873238905275765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1576823204379609056694758955383275125650509645873238905275765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1576823204379609056694758955383275125650509645873238905275765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F03AtanP2 * (q11EdgeS002G024082F03AtanDown ^ 2)) = q11EdgeS002G024082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F03AtanDown ^ 2) 2 q11EdgeS002G024082F03AtanP2 q11EdgeS002G024082F03AtanP3 q11EdgeS002G024082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c75527ad25a76390 : q11EdgeS002G024082F03AtanP4 = N3.frac (1835315235396023111110646195483038768505170514536065049217513734690688857033125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G024082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F03AtanP4_exact : (q11EdgeS002G024082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G024082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G024082F03AtanP4 = N3.frac (1835315235396023111110646195483038768505170514536065049217513734690688857033125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c75527ad25a76390
  have hBridge2 : q11EdgeS002G024082F03AtanP3 = N3.frac (1576823204379609056694758955383275125650509645873238905275765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a5bffbe48176d490
  have hBridge3 : q11EdgeS002G024082F03AtanDown = N3.frac (34116449965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34116449965 : Int) * (34116449965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1163932158214348501225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F03AtanDown ^ 2) = (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) := pow_two q11EdgeS002G024082F03AtanDown
  have hBridge10 : (q11EdgeS002G024082F03AtanDown ^ 2) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1576823204379609056694758955383275125650509645873238905275765625 : Int) * (1163932158214348501225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1835315235396023111110646195483038768505170514536065049217513734690688857033125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F03AtanP3 * (q11EdgeS002G024082F03AtanDown ^ 2)) = N3.frac (1835315235396023111110646195483038768505170514536065049217513734690688857033125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1835315235396023111110646195483038768505170514536065049217513734690688857033125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1835315235396023111110646195483038768505170514536065049217513734690688857033125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F03AtanP3 * (q11EdgeS002G024082F03AtanDown ^ 2)) = q11EdgeS002G024082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F03AtanDown ^ 2) 3 q11EdgeS002G024082F03AtanP3 q11EdgeS002G024082F03AtanP4 q11EdgeS002G024082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a485036d6228d658 : q11EdgeS002G024082F03AtanP5 = N3.frac (2136182422938168234315433826275091823366923276079585595017984592122052871924920558862607946407961416015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G024082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F03AtanP5_exact : (q11EdgeS002G024082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G024082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G024082F03AtanP5 = N3.frac (2136182422938168234315433826275091823366923276079585595017984592122052871924920558862607946407961416015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a485036d6228d658
  have hBridge2 : q11EdgeS002G024082F03AtanP4 = N3.frac (1835315235396023111110646195483038768505170514536065049217513734690688857033125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c75527ad25a76390
  have hBridge3 : q11EdgeS002G024082F03AtanDown = N3.frac (34116449965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34116449965 : Int) * (34116449965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1163932158214348501225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F03AtanDown ^ 2) = (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) := pow_two q11EdgeS002G024082F03AtanDown
  have hBridge10 : (q11EdgeS002G024082F03AtanDown ^ 2) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1835315235396023111110646195483038768505170514536065049217513734690688857033125390625 : Int) * (1163932158214348501225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2136182422938168234315433826275091823366923276079585595017984592122052871924920558862607946407961416015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F03AtanP4 * (q11EdgeS002G024082F03AtanDown ^ 2)) = N3.frac (2136182422938168234315433826275091823366923276079585595017984592122052871924920558862607946407961416015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2136182422938168234315433826275091823366923276079585595017984592122052871924920558862607946407961416015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2136182422938168234315433826275091823366923276079585595017984592122052871924920558862607946407961416015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F03AtanP4 * (q11EdgeS002G024082F03AtanDown ^ 2)) = q11EdgeS002G024082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F03AtanDown ^ 2) 4 q11EdgeS002G024082F03AtanP4 q11EdgeS002G024082F03AtanP5 q11EdgeS002G024082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b299aeb936cc0677 : q11EdgeS002G024082F03AtanP6 = N3.frac (2486371417869978354233797967994982582167350791435694278822222921230575622851175375422834895089956283331123819899327929931640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G024082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F03AtanP6_exact : (q11EdgeS002G024082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G024082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G024082F03AtanP6 = N3.frac (2486371417869978354233797967994982582167350791435694278822222921230575622851175375422834895089956283331123819899327929931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b299aeb936cc0677
  have hBridge2 : q11EdgeS002G024082F03AtanP5 = N3.frac (2136182422938168234315433826275091823366923276079585595017984592122052871924920558862607946407961416015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a485036d6228d658
  have hBridge3 : q11EdgeS002G024082F03AtanDown = N3.frac (34116449965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34116449965 : Int) * (34116449965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1163932158214348501225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F03AtanDown ^ 2) = (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanDown) := pow_two q11EdgeS002G024082F03AtanDown
  have hBridge10 : (q11EdgeS002G024082F03AtanDown ^ 2) = N3.frac (1163932158214348501225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2136182422938168234315433826275091823366923276079585595017984592122052871924920558862607946407961416015625 : Int) * (1163932158214348501225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2486371417869978354233797967994982582167350791435694278822222921230575622851175375422834895089956283331123819899327929931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F03AtanP5 * (q11EdgeS002G024082F03AtanDown ^ 2)) = N3.frac (2486371417869978354233797967994982582167350791435694278822222921230575622851175375422834895089956283331123819899327929931640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2486371417869978354233797967994982582167350791435694278822222921230575622851175375422834895089956283331123819899327929931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2486371417869978354233797967994982582167350791435694278822222921230575622851175375422834895089956283331123819899327929931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F03AtanP5 * (q11EdgeS002G024082F03AtanDown ^ 2)) = q11EdgeS002G024082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F03AtanDown ^ 2) 5 q11EdgeS002G024082F03AtanP5 q11EdgeS002G024082F03AtanP6 q11EdgeS002G024082F03AtanP5_exact hBridge19
def q11EdgeS002G024082F03AtanSeries : QI := ⟨((73782891033581807405570234811904142150004827896899973314002667403369176308702470900991839405245393435821608813626704546397020855348591833046507081043433143995 : Rat) / (693 * 2 ^ 520)), ((73782891035745179159982991749484186847899236316153676408783697749546106999304894024241887001427154625025823138846189959819913950379577159028778689599071142213 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS002G024082F03AtanShifted : QI := ⟨((73782891033581807405570234811904142150004827896899973314002667403369176308702470900991839405245393435821608813626704546397020855348591833046507081043433143995 : Rat) / (693 * 2 ^ 520)), ((73782891035745179159982991749484186847899236316153676408783697749546106999304894024241887001427154625025823138846189959819913950379577159028778689599071142213 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS002G024082F03AtanPositive : QI := ⟨((349292330236139302830379869102491831234592905869799172705234310525762360053002224099498885590569137784661891483820762217381859840282099652509134488088962573210119734442120139 : Rat) / (66089630126953125 * 2 ^ 520)), ((349292330236345618039416316521062953025393053074547537806447796911458314119505589717850726674230999232902796187215218644948489150367084042055680036791693427590086899818245173 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS002G024082F03AtanValue : QI := ⟨((846501659397 : Rat) / 549755813888), ((423250829699 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_379ec2bc39db60f9 : q11EdgeS002G024082F03AtanSeries.lo = N3.frac (73782891033581807405570234811904142150004827896899973314002667403369176308702470900991839405245393435821608813626704546397020855348591833046507081043433143995) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e161fd5de9da9b5 : q11EdgeS002G024082F03AtanSeries.hi = N3.frac (73782891035745179159982991749484186847899236316153676408783697749546106999304894024241887001427154625025823138846189959819913950379577159028778689599071142213) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F03AtanSeries_exact : atser q11EdgeS002G024082F03AtanRatio = q11EdgeS002G024082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G024082F03AtanRatio q11EdgeS002G024082F03AtanDown q11EdgeS002G024082F03AtanUp q11EdgeS002G024082F03AtanH0 q11EdgeS002G024082F03AtanP6 q11EdgeS002G024082F03AtanSeries
    q11EdgeS002G024082F03AtanDown_exact q11EdgeS002G024082F03AtanUp_exact q11EdgeS002G024082F03AtanH0_exact q11EdgeS002G024082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F03AtanDown = N3.frac (34116449965) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G024082F03AtanUp = N3.frac (17058224983) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G024082F03AtanH0 = N3.frac (1788925197777139022416994078447089928015848951390610658277600551122052804565296950193660967812230567530775202335185264827593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_087d5a22c2cb3cf5
  have hBridge7 : q11EdgeS002G024082F03AtanP6 = N3.frac (2486371417869978354233797967994982582167350791435694278822222921230575622851175375422834895089956283331123819899327929931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b299aeb936cc0677
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (34116449965 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34116449965 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G024082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (34116449965 : Int) * (1788925197777139022416994078447089928015848951390610658277600551122052804565296950193660967812230567530775202335185264827593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (61031777001091492679138391843041428429008162477115485693923472282611939115039876976649131468539439672207245788131099246495850935884245 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanH0) = N3.frac (61031777001091492679138391843041428429008162477115485693923472282611939115039876976649131468539439672207245788131099246495850935884245) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34116449965 : Int) * (2486371417869978354233797967994982582167350791435694278822222921230575622851175375422834895089956283331123819899327929931640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (84826166072167223397850414287019494635558924532619014378475127422239069465150835337053237416792517714303649328815092658639843253173828125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanP6) = N3.frac (84826166072167223397850414287019494635558924532619014378475127422239069465150835337053237416792517714303649328815092658639843253173828125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (84826166072167223397850414287019494635558924532619014378475127422239069465150835337053237416792517714303649328815092658639843253173828125 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6525089697859017184450031868232268818119917271739924182959625186326082266550064256696402878214809054946434563755007127587680250244140625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanP6) / (13 : Rat)) = N3.frac (6525089697859017184450031868232268818119917271739924182959625186326082266550064256696402878214809054946434563755007127587680250244140625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((61031777001091492679138391843041428429008162477115485693923472282611939115039876976649131468539439672207245788131099246495850935884245 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (6525089697859017184450031868232268818119917271739924182959625186326082266550064256696402878214809054946434563755007127587680250244140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (73782891033581807405570234811904142150004827896899973314002667403369176308702470900991839405245393435821608813626704546397020855348591833046507081043433143995 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanH0) - ((q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanP6) / (13 : Rat))) = N3.frac (73782891033581807405570234811904142150004827896899973314002667403369176308702470900991839405245393435821608813626704546397020855348591833046507081043433143995) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((61031777001091492679138391843041428429008162477115485693923472282611939115039876976649131468539439672207245788131099246495850935884245 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (6525089697859017184450031868232268818119917271739924182959625186326082266550064256696402878214809054946434563755007127587680250244140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (73782891033581807414614009133136739967652572066269897895916872742000711226284511409239789426683782495602823202832429896552779160713031711883031907881812050245 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanH0) + ((q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanP6) / (13 : Rat))) = N3.frac (73782891033581807414614009133136739967652572066269897895916872742000711226284511409239789426683782495602823202832429896552779160713031711883031907881812050245) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17058224983 : Int) * 1099511627776 - (34116449965 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G024082F03AtanUp - q11EdgeS002G024082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((73782891033581807414614009133136739967652572066269897895916872742000711226284511409239789426683782495602823202832429896552779160713031711883031907881812050245 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 520 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (73782891035745179159982991749484186847899236316153676408783697749546106999304894024241887001427154625025823138846189959819913950379577159028778689599071142213 : Int) * ((693 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanH0) + ((q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G024082F03AtanUp - q11EdgeS002G024082F03AtanDown)) = N3.frac (73782891035745179159982991749484186847899236316153676408783697749546106999304894024241887001427154625025823138846189959819913950379577159028778689599071142213) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G024082F03AtanSeries.lo = N3.frac (73782891033581807405570234811904142150004827896899973314002667403369176308702470900991839405245393435821608813626704546397020855348591833046507081043433143995) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_379ec2bc39db60f9
  have hBridge52 : q11EdgeS002G024082F03AtanSeries.hi = N3.frac (73782891035745179159982991749484186847899236316153676408783697749546106999304894024241887001427154625025823138846189959819913950379577159028778689599071142213) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e161fd5de9da9b5
  have hInt53 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (73782891033581807405570234811904142150004827896899973314002667403369176308702470900991839405245393435821608813626704546397020855348591833046507081043433143995 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (73782891033581807405570234811904142150004827896899973314002667403369176308702470900991839405245393435821608813626704546397020855348591833046507081043433143995 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanH0) - ((q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanP6) / (13 : Rat))) = q11EdgeS002G024082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (73782891035745179159982991749484186847899236316153676408783697749546106999304894024241887001427154625025823138846189959819913950379577159028778689599071142213 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (73782891035745179159982991749484186847899236316153676408783697749546106999304894024241887001427154625025823138846189959819913950379577159028778689599071142213 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanH0) + ((q11EdgeS002G024082F03AtanDown * q11EdgeS002G024082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G024082F03AtanUp - q11EdgeS002G024082F03AtanDown)) = q11EdgeS002G024082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cbaf0068f0edc72d : q11EdgeS002G024082F03AtanShifted.lo = N3.frac (73782891033581807405570234811904142150004827896899973314002667403369176308702470900991839405245393435821608813626704546397020855348591833046507081043433143995) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1502175163c487e8 : q11EdgeS002G024082F03AtanShifted.hi = N3.frac (73782891035745179159982991749484186847899236316153676408783697749546106999304894024241887001427154625025823138846189959819913950379577159028778689599071142213) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F03AtanShifted_exact : atanS q11EdgeS002G024082F03AtanReduced = q11EdgeS002G024082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G024082F03AtanReduced q11EdgeS002G024082F03AtanRatio q11EdgeS002G024082F03AtanIndex q11EdgeS002G024082F03AtanSeries q11EdgeS002G024082F03AtanShifted
    q11EdgeS002G024082F03AtanIndex_exact q11EdgeS002G024082F03AtanRatio_exact q11EdgeS002G024082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F03AtanSeries.lo = N3.frac (73782891033581807405570234811904142150004827896899973314002667403369176308702470900991839405245393435821608813626704546397020855348591833046507081043433143995) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_379ec2bc39db60f9
  have hBridge5 : q11EdgeS002G024082F03AtanSeries.hi = N3.frac (73782891035745179159982991749484186847899236316153676408783697749546106999304894024241887001427154625025823138846189959819913950379577159028778689599071142213) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e161fd5de9da9b5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (73782891033581807405570234811904142150004827896899973314002667403369176308702470900991839405245393435821608813626704546397020855348591833046507081043433143995 : Int) * 1) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (73782891033581807405570234811904142150004827896899973314002667403369176308702470900991839405245393435821608813626704546397020855348591833046507081043433143995 : Int) * 1 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G024082F03AtanSeries.lo) = N3.frac (73782891033581807405570234811904142150004827896899973314002667403369176308702470900991839405245393435821608813626704546397020855348591833046507081043433143995) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (73782891035745179159982991749484186847899236316153676408783697749546106999304894024241887001427154625025823138846189959819913950379577159028778689599071142213 : Int) * 1) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (73782891035745179159982991749484186847899236316153676408783697749546106999304894024241887001427154625025823138846189959819913950379577159028778689599071142213 : Int) * 1 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G024082F03AtanSeries.hi) = N3.frac (73782891035745179159982991749484186847899236316153676408783697749546106999304894024241887001427154625025823138846189959819913950379577159028778689599071142213) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G024082F03AtanShifted.lo = N3.frac (73782891033581807405570234811904142150004827896899973314002667403369176308702470900991839405245393435821608813626704546397020855348591833046507081043433143995) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbaf0068f0edc72d
  have hBridge17 : q11EdgeS002G024082F03AtanShifted.hi = N3.frac (73782891035745179159982991749484186847899236316153676408783697749546106999304894024241887001427154625025823138846189959819913950379577159028778689599071142213) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1502175163c487e8
  have hInt18 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (73782891033581807405570234811904142150004827896899973314002667403369176308702470900991839405245393435821608813626704546397020855348591833046507081043433143995 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (73782891033581807405570234811904142150004827896899973314002667403369176308702470900991839405245393435821608813626704546397020855348591833046507081043433143995 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G024082F03AtanSeries.lo) = q11EdgeS002G024082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (73782891035745179159982991749484186847899236316153676408783697749546106999304894024241887001427154625025823138846189959819913950379577159028778689599071142213 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (73782891035745179159982991749484186847899236316153676408783697749546106999304894024241887001427154625025823138846189959819913950379577159028778689599071142213 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G024082F03AtanSeries.hi) = q11EdgeS002G024082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G024082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d82caeaea7157e25 : q11EdgeS002G024082F03AtanPositive.lo = N3.frac (349292330236139302830379869102491831234592905869799172705234310525762360053002224099498885590569137784661891483820762217381859840282099652509134488088962573210119734442120139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6720e23618c0ee10 : q11EdgeS002G024082F03AtanPositive.hi = N3.frac (349292330236345618039416316521062953025393053074547537806447796911458314119505589717850726674230999232902796187215218644948489150367084042055680036791693427590086899818245173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F03AtanPositive_exact : atanP q11EdgeS002G024082F03AtanMagnitude = q11EdgeS002G024082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G024082F03AtanMagnitude q11EdgeS002G024082F03AtanReduced q11EdgeS002G024082F03AtanShifted q11EdgeS002G024082F03AtanPositive
    q11EdgeS002G024082F03AtanReduced_exact q11EdgeS002G024082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F03AtanMagnitude = N3.frac (98800199262485935567) (3065644755000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3065644755000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3065644754999999999 rfl
  have hInt7 : (1 : Int) * 3065644755000000000 < (98800199262485935567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95734554507485935566 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G024082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G024082F03AtanShifted.lo = N3.frac (73782891033581807405570234811904142150004827896899973314002667403369176308702470900991839405245393435821608813626704546397020855348591833046507081043433143995) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbaf0068f0edc72d
  have hBridge24 : q11EdgeS002G024082F03AtanShifted.hi = N3.frac (73782891035745179159982991749484186847899236316153676408783697749546106999304894024241887001427154625025823138846189959819913950379577159028778689599071142213) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1502175163c487e8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 520 : Nat) : Int) - (73782891035745179159982991749484186847899236316153676408783697749546106999304894024241887001427154625025823138846189959819913950379577159028778689599071142213 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (349292330236139302830379869102491831234592905869799172705234310525762360053002224099498885590569137784661891483820762217381859840282099652509134488088962573210119734442120139 : Int) * 100000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082F03AtanShifted.hi) = N3.frac (349292330236139302830379869102491831234592905869799172705234310525762360053002224099498885590569137784661891483820762217381859840282099652509134488088962573210119734442120139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 520 : Nat) : Int) - (73782891033581807405570234811904142150004827896899973314002667403369176308702470900991839405245393435821608813626704546397020855348591833046507081043433143995 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (349292330236345618039416316521062953025393053074547537806447796911458314119505589717850726674230999232902796187215218644948489150367084042055680036791693427590086899818245173 : Int) * 200000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082F03AtanShifted.lo) = N3.frac (349292330236345618039416316521062953025393053074547537806447796911458314119505589717850726674230999232902796187215218644948489150367084042055680036791693427590086899818245173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G024082F03AtanPositive.lo = N3.frac (349292330236139302830379869102491831234592905869799172705234310525762360053002224099498885590569137784661891483820762217381859840282099652509134488088962573210119734442120139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d82caeaea7157e25
  have hBridge46 : q11EdgeS002G024082F03AtanPositive.hi = N3.frac (349292330236345618039416316521062953025393053074547537806447796911458314119505589717850726674230999232902796187215218644948489150367084042055680036791693427590086899818245173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6720e23618c0ee10
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (349292330236139302830379869102491831234592905869799172705234310525762360053002224099498885590569137784661891483820762217381859840282099652509134488088962573210119734442120139 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (349292330236139302830379869102491831234592905869799172705234310525762360053002224099498885590569137784661891483820762217381859840282099652509134488088962573210119734442120139 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082F03AtanShifted.hi) = q11EdgeS002G024082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (349292330236345618039416316521062953025393053074547537806447796911458314119505589717850726674230999232902796187215218644948489150367084042055680036791693427590086899818245173 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (349292330236345618039416316521062953025393053074547537806447796911458314119505589717850726674230999232902796187215218644948489150367084042055680036791693427590086899818245173 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082F03AtanShifted.lo) = q11EdgeS002G024082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G024082F03AtanValue_exact : atanI q11EdgeS002G024082F03AtanArgument = q11EdgeS002G024082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G024082F03AtanArgument q11EdgeS002G024082F03AtanMagnitude q11EdgeS002G024082F03AtanPositive q11EdgeS002G024082F03AtanValue
    q11EdgeS002G024082F03AtanMagnitude_exact q11EdgeS002G024082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F03AtanArgument = N3.frac (98800199262485935567) (3065644755000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3065644755000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3065644754999999999 rfl
  have hInt7 : (0 : Int) * 3065644755000000000 ≤ (98800199262485935567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98800199262485935567 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G024082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082F03AtanPositive.lo = N3.frac (349292330236139302830379869102491831234592905869799172705234310525762360053002224099498885590569137784661891483820762217381859840282099652509134488088962573210119734442120139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d82caeaea7157e25
  have hBridge10 : q11EdgeS002G024082F03AtanPositive.hi = N3.frac (349292330236345618039416316521062953025393053074547537806447796911458314119505589717850726674230999232902796187215218644948489150367084042055680036791693427590086899818245173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6720e23618c0ee10
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1693003318794 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (349292330236139302830379869102491831234592905869799172705234310525762360053002224099498885590569137784661891483820762217381859840282099652509134488088962573210119734442120139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 214348486479782585189865922009535095499108287213583844076791471078588710819090567220633720056797754379603661106491637425128151022814552268876162800995019692316365288441380864 rfl
  have hInt13 : (349292330236139302830379869102491831234592905869799172705234310525762360053002224099498885590569137784661891483820762217381859840282099652509134488088962573210119734442120139 : Int) * 1099511627776 < ((1693003318794 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12497482647420046402048123980617525749505006577200545834400620730473361271753379432776897341387403710952786103548275495810604855815305469719504160948737107683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS002G024082F03AtanPositive.lo) = N3.frac (1693003318794) 1099511627776 := root129_rdn_cert (1693003318794 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1693003318796 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (349292330236345618039416316521062953025393053074547537806447796911458314119505589717850726674230999232902796187215218644948489150367084042055680036791693427590086899818245173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 214348488675189959303319208248396468843786262332790862986172797547968726344752188750748182384150498505180473184942155933322434190056669302147182674788180100452188709084725247 rfl
  have hInt17 : (349292330236345618039416316521062953025393053074547537806447796911458314119505589717850726674230999232902796187215218644948489150367084042055680036791693427590086899818245173 : Int) * 1099511627776 ≤ (1693003318796 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12497480452012672288594837741756152404827031457993526925019294261093345746091757902662435014034659585375974025097756987616321688573188436448484287155576699547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS002G024082F03AtanPositive.hi) = N3.frac (1693003318796) 1099511627776 := root129_rup_cert (1693003318796 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G024082F03AtanValue.lo = N3.frac (846501659397) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G024082F03AtanValue.hi = N3.frac (423250829699) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1693003318794 : Int) * 549755813888 = (846501659397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G024082F03AtanPositive.lo) = q11EdgeS002G024082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1693003318796 : Int) * 274877906944 = (423250829699 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G024082F03AtanPositive.hi) = q11EdgeS002G024082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G024082F03 : EV := ⟨⟨((5320251938499 : Rat) / 1099511627776), ((2660125969253 : Rat) / 549755813888)⟩, ⟨((487561683649 : Rat) / 274877906944), ((1950246734597 : Rat) / 1099511627776)⟩, ⟨((846501659397 : Rat) / 549755813888), ((423250829699 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G024082F03AtU_exact : edge q11EdgeS002G024082F03U q11EdgeS002G024082Y = q11EdgeS002G024082F03 := by
  refine q11Edge082_exact q11EdgeS002G024082F03U q11EdgeS002G024082Y q11EdgeS002G024082F03LogArgument q11EdgeS002G024082F03AtanArgument q11EdgeS002G024082F03LogValue q11EdgeS002G024082F03AtanValue q11EdgeS002G024082F03
    q11EdgeS002G024082F03LogArgument_exact q11EdgeS002G024082F03AtanArgument_exact q11EdgeS002G024082F03LogValue_exact q11EdgeS002G024082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F03U = N3.frac (296400597787457806701) (50322585762570245000) := rfl
  have hBridge5 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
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
  have hInt17 : 0 < (50322585762570245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50322585762570244999 rfl
  have hInt18 : (0 : Int) * 50322585762570245000 ≤ (296400597787457806701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 296400597787457806701 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G024082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10064517152514049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10064517152514048 rfl
  have hInt22 : (0 : Int) * 10064517152514049 ≤ (1839386853000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839386853000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G024082F03LogValue.lo = N3.frac (487561683649) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G024082F03LogValue.hi = N3.frac (1950246734597) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (487561683649 : Int) * (274877906944 : Int) = (487561683649 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F03LogValue.lo) = N3.frac (487561683649) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1950246734597 : Int) * (1099511627776 : Int) = (1950246734597 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F03LogValue.hi) = N3.frac (1950246734597) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G024082F03AtanValue.lo = N3.frac (846501659397) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G024082F03AtanValue.hi = N3.frac (423250829699) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((487561683649 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (212683776705 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F03LogValue.lo) - (1 : Rat)) = N3.frac (212683776705) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2766513409285048616674656256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (296400597787457806701 : Int) * (212683776705 : Int) * (2766513409285048616674656256000 : Int) = (12607919711011238642000907340041 : Int) * 50322585762570245000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F03LogValue.lo) - (1 : Rat))) = N3.frac (12607919711011238642000907340041) (2766513409285048616674656256000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86453544040157769271083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1839386853000000 : Int) * (846501659397 : Int) * (86453544040157769271083008 : Int) = (24328812864648839181890625 : Int) * 10064517152514049 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G024082Y * q11EdgeS002G024082F03AtanValue.lo) = N3.frac (24328812864648839181890625) (86453544040157769271083008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2766513409285048616674656256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86453544040157769271083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2766513409285048616674656256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12607919711011238642000907340041 : Int) * 86453544040157769271083008 + (24328812864648839181890625 : Int) * 2766513409285048616674656256000) * (2766513409285048616674656256000 : Int) = (13386441722680001495821407340041 : Int) * 2766513409285048616674656256000 * 86453544040157769271083008 := rfl
  have hBridge57 : ((q11EdgeS002G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F03AtanValue.lo)) = N3.frac (13386441722680001495821407340041) (2766513409285048616674656256000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1950246734597 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (850735106821 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F03LogValue.hi) - (1 : Rat)) = N3.frac (850735106821) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55330268185700972333493125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (296400597787457806701 : Int) * (850735106821 : Int) * (55330268185700972333493125120000 : Int) = (252158394220521173437805604607521 : Int) * 50322585762570245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F03LogValue.hi) - (1 : Rat))) = N3.frac (252158394220521173437805604607521) (55330268185700972333493125120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (43226772020078884635541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1839386853000000 : Int) * (423250829699 : Int) * (43226772020078884635541504 : Int) = (12164406432338789800734375 : Int) * 10064517152514049 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G024082Y * q11EdgeS002G024082F03AtanValue.hi) = N3.frac (12164406432338789800734375) (43226772020078884635541504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55330268185700972333493125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (43226772020078884635541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55330268185700972333493125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((252158394220521173437805604607521 : Int) * 43226772020078884635541504 + (12164406432338789800734375 : Int) * 55330268185700972333493125120000) * (55330268185700972333493125120000 : Int) = (267728834453914824382745604607521 : Int) * 55330268185700972333493125120000 * 43226772020078884635541504 := rfl
  have hBridge77 : ((q11EdgeS002G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F03AtanValue.hi)) = N3.frac (267728834453914824382745604607521) (55330268185700972333493125120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2766513409285048616674656256000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5320251938499 : Int) * 2766513409285048616674656256000 ≤ (13386441722680001495821407340041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192733311912125447156652834816 rfl
  have hInt80 : (13386441722680001495821407340041 : Int) * 1099511627776 < ((5320251938499 : Int)+1) * 2766513409285048616674656256000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2573780097372923169518003421183 rfl
  have hBridge81 : (rdn ((q11EdgeS002G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F03AtanValue.lo))) = N3.frac (5320251938499) 1099511627776 := root129_rdn_cert (5320251938499 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55330268185700972333493125120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5320251938506 : Int)-1) * 55330268185700972333493125120000 < (267728834453914824382745604607521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17993233199621912354189576503295 rfl
  have hInt84 : (267728834453914824382745604607521 : Int) * 1099511627776 ≤ (5320251938506 : Int) * 55330268185700972333493125120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37337034986079059979303548616704 rfl
  have hBridge85 : (rup ((q11EdgeS002G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F03AtanValue.hi))) = N3.frac (5320251938506) 1099511627776 := root129_rup_cert (5320251938506 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G024082F03.g.lo = N3.frac (5320251938499) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5320251938499 : Int) * 1099511627776 = (5320251938499 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F03AtanValue.lo))) = q11EdgeS002G024082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G024082F03.g.hi = N3.frac (2660125969253) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5320251938506 : Int) * 549755813888 = (2660125969253 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F03AtanValue.hi))) = q11EdgeS002G024082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G024082F03.l.lo = N3.frac (487561683649) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (487561683649 : Int) * 274877906944 = (487561683649 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F03LogValue.lo) = q11EdgeS002G024082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G024082F03.l.hi = N3.frac (1950246734597) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1950246734597 : Int) * 1099511627776 = (1950246734597 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F03LogValue.hi) = q11EdgeS002G024082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G024082F03.a.lo = N3.frac (846501659397) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (846501659397 : Int) * 549755813888 = (846501659397 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G024082F03AtanValue.lo = q11EdgeS002G024082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G024082F03.a.hi = N3.frac (423250829699) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (423250829699 : Int) * 274877906944 = (423250829699 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G024082F03AtanValue.hi = q11EdgeS002G024082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G024082F03_exact : edge (q11EdgeS002G024082X + frequencyEdge 3) q11EdgeS002G024082Y = q11EdgeS002G024082F03 := by
  rw [q11EdgeS002G024082F03U_exact]
  exact q11EdgeS002G024082F03AtU_exact

end Li2Lean.P0.Q11Data
end
